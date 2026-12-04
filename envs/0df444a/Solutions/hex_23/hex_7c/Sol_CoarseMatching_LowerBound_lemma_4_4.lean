-- Prove2me | solution 1 for CoarseMatching.LowerBound.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:44:13.335515+00:00
-- url     : https://prove2.me/submissions/1da0b987-0183-4423-b294-dc44b14d4298

import Mathlib
import Definitions.hex_72.hex_e5.Def_CoarseMatching_LowerBound_UniqueDisjointness
import Definitions.hex_32.hex_d1.Def_CoarseMatching_LowerBound_HiddenCore

section
open MeasureTheory
open scoped BigOperators

namespace CoarseMatching.LowerBound.Dev.L44

noncomputable section

/-! ### Finite expectations under a `PMF` -/

def E {α : Type} [Fintype α] (p : PMF α) (g : α → ℝ) : ℝ := ∑ a, (p a).toReal * g a

lemma E_pure {α : Type} [Fintype α] (a : α) (g : α → ℝ) : E (PMF.pure a) g = g a := by
  classical
  unfold E
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

lemma E_bind {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    E (p.bind f) g = E p (fun a => E (f a) g) := by
  unfold E
  have h : ∀ b, ((p.bind f) b).toReal = ∑ a, (p a).toReal * (f a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)
  simp_rw [h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma E_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (g : β → ℝ) :
    E (p.map f) g = E p (fun a => g (f a)) := by
  rw [← PMF.bind_pure_comp, E_bind]
  unfold E
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  exact E_pure (f a) g

lemma E_uniformOfFinset {α : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    E (PMF.uniformOfFinset s hs) g = 𝔼 a ∈ s, g a := by
  classical
  unfold E
  rw [Finset.expect_eq_sum_div_card]
  have h : ∀ a, ((PMF.uniformOfFinset s hs) a).toReal * g a
      = if a ∈ s then g a / (s.card : ℝ) else 0 := by
    intro a
    rw [PMF.uniformOfFinset_apply]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
    · simp
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]

lemma E_uniform {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    E (PMF.uniformOfFintype α) g = 𝔼 a, g a := by
  unfold PMF.uniformOfFintype
  exact E_uniformOfFinset _ _ g

/-! ### Lifting a protocol along local input constructions -/

section Lift

variable {X Y X' Y' L G : Type} [Fintype L] [Nonempty L] [Fintype G] [Nonempty G]

def uSource (K : Type) [Fintype K] [Nonempty K] : CaiZhuInfo.Matrix.RandomSource :=
  letI : MeasurableSpace K := ⊤
  { Carrier := K
    measurable := ⊤
    law := (PMF.uniformOfFintype K).toMeasure
    probability := inferInstance }

instance (K : Type) [Fintype K] [Nonempty K] : MeasurableSingletonClass (uSource K).Carrier :=
  ⟨fun _ => trivial⟩

instance (K : Type) [Fintype K] [Nonempty K] : Fintype (uSource K).Carrier :=
  inferInstanceAs (Fintype K)

def pairSource (R S : CaiZhuInfo.Matrix.RandomSource) : CaiZhuInfo.Matrix.RandomSource :=
  { Carrier := R.Carrier × S.Carrier
    measurable := inferInstance
    law := R.law.prod S.law
    probability := inferInstance }

def lift (π : Protocol X Y) (fA : X' → L → X) (fB : Y' → L → G → Y) : Protocol X' Y' where
  shared := pairSource (uSource L) π.shared
  privateA := π.privateA
  privateB := pairSource (uSource G) π.privateB
  tree := fun u => π.tree u.2
  sendA := fun x u a h => π.sendA (fA x u.1) u.2 a h
  sendB := fun y u b h => π.sendB (fB y u.1 b.1) u.2 b.2 h
  out := fun y u b h => π.out (fB y u.1 b.1) u.2 b.2 h
  tree_measurable := π.tree_measurable.comp measurable_snd
  sendA_measurable := by
    intro x h
    have key : Measurable (fun v : (uSource L).Carrier × (π.shared.Carrier × π.privateA.Carrier) =>
        π.sendA (fA x v.1) v.2.1 v.2.2 h) :=
      measurable_from_prod_countable_right (fun l => π.sendA_measurable (fA x l) h)
    exact key.comp (g := fun v : (uSource L).Carrier × (π.shared.Carrier × π.privateA.Carrier) =>
        π.sendA (fA x v.1) v.2.1 v.2.2 h)
      (f := fun u : ((uSource L).Carrier × π.shared.Carrier) × π.privateA.Carrier =>
        (u.1.1, (u.1.2, u.2)))
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  sendB_measurable := by
    intro y h
    have key : Measurable (fun v : ((uSource L).Carrier × (uSource G).Carrier) ×
        (π.shared.Carrier × π.privateB.Carrier) =>
        π.sendB (fB y v.1.1 v.1.2) v.2.1 v.2.2 h) :=
      measurable_from_prod_countable_right
        (fun l => π.sendB_measurable (fB y l.1 l.2) h)
    exact key.comp (f := fun u : ((uSource L).Carrier × π.shared.Carrier) ×
          ((uSource G).Carrier × π.privateB.Carrier) =>
        ((u.1.1, u.2.1), (u.1.2, u.2.2)))
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  out_measurable := by
    intro y h
    have key : Measurable (fun v : ((uSource L).Carrier × (uSource G).Carrier) ×
        (π.shared.Carrier × π.privateB.Carrier) =>
        π.out (fB y v.1.1 v.1.2) v.2.1 v.2.2 h) :=
      measurable_from_prod_countable_right
        (fun l => π.out_measurable (fB y l.1 l.2) h)
    exact key.comp (f := fun u : ((uSource L).Carrier × π.shared.Carrier) ×
          ((uSource G).Carrier × π.privateB.Carrier) =>
        ((u.1.1, u.2.1), (u.1.2, u.2.2)))
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

variable (π : Protocol X Y) (fA : X' → L → X) (fB : Y' → L → G → Y)

/-- The coins of `π` seen inside the coins of the lifted protocol. -/
def proj (c : (lift π fA fB).Coins) : π.Coins := (c.1.2, (c.2.1, c.2.2.2))

def lamOf (c : (lift π fA fB).Coins) : L := c.1.1

def grpOf (c : (lift π fA fB).Coins) : G := c.2.2.1

lemma mp_leftComm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun p : α × β × γ => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod κ)) (ν.prod (μ.prod κ)) := by
  have h1 := (measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id κ)
  have h3 := measurePreserving_prodAssoc ν μ κ
  exact h3.comp (h2.comp h1)

/-- Rearrangement of the coins of the lifted protocol. -/
def split (c : (lift π fA fB).Coins) :
    ((uSource L).Carrier × (uSource G).Carrier) × π.Coins :=
  ((c.1.1, c.2.2.1), (c.1.2, (c.2.1, c.2.2.2)))

def unsplit (p : ((uSource L).Carrier × (uSource G).Carrier) × π.Coins) :
    (lift π fA fB).Coins :=
  ((p.1.1, p.2.1), (p.2.2.1, (p.1.2, p.2.2.2)))

def splitEquiv : (lift π fA fB).Coins ≃ᵐ
    ((uSource L).Carrier × (uSource G).Carrier) × π.Coins where
  toFun := split π fA fB
  invFun := unsplit π fA fB
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    show Measurable (fun c : ((uSource L).Carrier × π.shared.Carrier) ×
        (π.privateA.Carrier × ((uSource G).Carrier × π.privateB.Carrier)) =>
      ((c.1.1, c.2.2.1), (c.1.2, (c.2.1, c.2.2.2))))
    fun_prop
  measurable_invFun := by
    show Measurable (fun p : ((uSource L).Carrier × (uSource G).Carrier) ×
        (π.shared.Carrier × (π.privateA.Carrier × π.privateB.Carrier)) =>
      ((p.1.1, p.2.1), (p.2.2.1, (p.1.2, p.2.2.2))))
    fun_prop

lemma split_mp : MeasurePreserving (splitEquiv π fA fB) (lift π fA fB).coinsLaw
    (((uSource L).law.prod (uSource G).law).prod π.coinsLaw) := by
  let μL := (uSource L).law
  let μR := π.shared.law
  let μA := π.privateA.law
  let μG := (uSource G).law
  let μB := π.privateB.law
  have s1 := measurePreserving_prodAssoc μL μR (μA.prod (μG.prod μB))
  have s2 : MeasurePreserving
      (Prod.map id (Prod.map id (fun p : π.privateA.Carrier × (uSource G).Carrier ×
          π.privateB.Carrier => (p.2.1, p.1, p.2.2))))
      (μL.prod (μR.prod (μA.prod (μG.prod μB))))
      (μL.prod (μR.prod (μG.prod (μA.prod μB)))) :=
    (MeasurePreserving.id μL).prod ((MeasurePreserving.id μR).prod (mp_leftComm μA μG μB))
  have s3 := (MeasurePreserving.id μL).prod (mp_leftComm μR μG (μA.prod μB))
  have s4 := (measurePreserving_prodAssoc μL μG (μR.prod (μA.prod μB))).symm
    MeasurableEquiv.prodAssoc
  exact s4.comp (s3.comp (s2.comp s1))

lemma prod_finite_apply {K Ω : Type*} [MeasurableSpace K] [Fintype K] [MeasurableSingletonClass K]
    [MeasurableSpace Ω] (μ : Measure K) [IsFiniteMeasure μ] (ν : Measure Ω) [SFinite ν]
    (T : Set (K × Ω)) :
    μ.prod ν T = ∑ k, μ {k} * ν (Prod.mk k ⁻¹' T) := by
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.prod_sum_left, Measure.sum_fintype, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left k).map_apply]

lemma lift_prob (x : X') (y : Y') :
    ((lift π fA fB).coinsLaw {c | (lift π fA fB).output x y c = true}).toReal =
      𝔼 l : L, 𝔼 g : G, (π.coinsLaw {c | π.output (fA x l) (fB y l g) c = true}).toReal := by
  set T : Set (((uSource L).Carrier × (uSource G).Carrier) × π.Coins) :=
    {p | π.output (fA x p.1.1) (fB y p.1.1 p.1.2) p.2 = true} with hT
  have h1 : {c | (lift π fA fB).output x y c = true} = (splitEquiv π fA fB) ⁻¹' T := rfl
  rw [h1, (split_mp π fA fB).measure_preimage_equiv, prod_finite_apply]
  have hw : ∀ k : (uSource L).Carrier × (uSource G).Carrier,
      ((uSource L).law.prod (uSource G).law) {k}
        = (Fintype.card L : ENNReal)⁻¹ * (Fintype.card G : ENNReal)⁻¹ := by
    intro k
    have : ({k} : Set ((uSource L).Carrier × (uSource G).Carrier)) = {k.1} ×ˢ {k.2} := by
      rw [Set.singleton_prod_singleton]
    rw [this, Measure.prod_prod]
    congr 1
    · show (@PMF.toMeasure L ⊤ (PMF.uniformOfFintype L)) {(show L from k.1)} = _
      rw [@PMF.toMeasure_apply_singleton L ⊤ (PMF.uniformOfFintype L) _ trivial,
        PMF.uniformOfFintype_apply]
    · show (@PMF.toMeasure G ⊤ (PMF.uniformOfFintype G)) {(show G from k.2)} = _
      rw [@PMF.toMeasure_apply_singleton G ⊤ (PMF.uniformOfFintype G) _ trivial,
        PMF.uniformOfFintype_apply]
  rw [ENNReal.toReal_sum]
  · simp_rw [hw, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, Fintype.expect_eq_sum_div_card]
    simp_rw [Fintype.expect_eq_sum_div_card]
    rw [← Finset.sum_div, div_div]
    have : ∑ k : (uSource L).Carrier × (uSource G).Carrier,
          (π.coinsLaw (Prod.mk k ⁻¹' T)).toReal
        = ∑ l : L, ∑ g : G, (π.coinsLaw {c | π.output (fA x l) (fB y l g) c = true}).toReal :=
      Fintype.sum_prod_type (α₁ := L) (α₂ := G)
        (f := fun k => (π.coinsLaw {c | π.output (fA x k.1) (fB y k.1 k.2) c = true}).toReal)
    rw [this, div_eq_mul_inv, mul_inv, mul_comm]
    ring
  · intro k _
    rw [hw]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (measure_ne_top _ _)
    · simp
    · simp

lemma proj_mp (π : Protocol X Y) (fA : X' → L → X) (fB : Y' → L → G → Y) :
    MeasurePreserving (proj π fA fB) (lift π fA fB).coinsLaw π.coinsLaw :=
  (measurePreserving_snd (μ := (uSource L).law.prod (uSource G).law) (ν := π.coinsLaw)).comp
    (split_mp π fA fB)

lemma lift_TD (h : π.TranscriptDetermined) : (lift π fA fB).TranscriptDetermined := by
  obtain ⟨g, hg, hae⟩ := h
  refine ⟨fun t => g (t.1.2, t.2), ?_, ?_⟩
  · exact hg.comp (g := g)
      (f := fun t : ((uSource L).Carrier × π.shared.Carrier) × List Bool => (t.1.2, t.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  · intro x y
    have : ∀ᵐ c ∂(lift π fA fB).coinsLaw, ∀ k : L × G,
        π.output (fA x k.1) (fB y k.1 k.2) (proj π fA fB c)
          = g (π.transcript (fA x k.1) (fB y k.1 k.2) (proj π fA fB c)) := by
      rw [ae_all_iff]
      intro k
      exact (proj_mp π fA fB).quasiMeasurePreserving.ae (hae (fA x k.1) (fB y k.1 k.2))
    filter_upwards [this] with c hc
    exact hc (lamOf π fA fB c, grpOf π fA fB c)

variable (D : X → Y → Prop) (D' : X' → Y' → Prop)

lemma lift_preserves (hD : ∀ x y, D' x y → ∀ l g, D (fA x l) (fB y l g)) :
    Preserves D D' π (lift π fA fB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Lb h x y hxy c
    exact h _ _ (hD x y hxy _ _) (proj π fA fB c)
  · intro bs h x y hxy c
    exact h _ _ (hD x y hxy _ _) (proj π fA fB c)
  · intro bs h x y hxy c
    exact h _ _ (hD x y hxy _ _) (proj π fA fB c)
  · intro b h x y hxy c
    exact h _ _ (hD x y hxy _ _) (proj π fA fB c)

lemma lift_outputSent (hD : ∀ x y, D' x y → ∀ l g, D (fA x l) (fB y l g))
    (h : OutputSentOn D π) : OutputSentOn D' (lift π fA fB) :=
  fun x y hxy c => h _ _ (hD x y hxy _ _) (proj π fA fB c)

lemma lift_acceptance [Fintype X'] [Fintype Y'] (μ : PMF (X' × Y')) :
    acceptance (lift π fA fB) μ = E μ (fun xy => 𝔼 l : L, 𝔼 g : G,
      (π.coinsLaw {c | π.output (fA xy.1 l) (fB xy.2 l g) c = true}).toReal) := by
  unfold acceptance E
  exact Finset.sum_congr rfl (fun xy _ => by rw [lift_prob])

end Lift

/-! ### The symmetry of the Hidden-Core sampling -/

section Sym

variable {U : Type} [Fintype U] [DecidableEq U]

def Sz (h d z : ℕ) : Finset (Finset U × Finset U) :=
  Finset.univ.filter (fun p => p.1.card = h ∧ p.2.card = d ∧ (p.2 \ p.1).card = z)

lemma mem_Sz {h d z : ℕ} {p : Finset U × Finset U} :
    p ∈ Sz h d z ↔ p.1.card = h ∧ p.2.card = d ∧ (p.2 \ p.1).card = z := by
  simp [Sz]

def mv (ρ : Equiv.Perm U) (p : Finset U × Finset U) : Finset U × Finset U :=
  (p.1.map ρ.toEmbedding, p.2.map ρ.toEmbedding)

lemma map_sdiff' {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W) (s t : Finset V) :
    s.map f \ t.map f = (s \ t).map f := by
  simp only [Finset.map_eq_image]
  rw [Finset.image_sdiff _ _ f.injective]

lemma mv_mem (ρ : Equiv.Perm U) {h d z : ℕ} {p : Finset U × Finset U} (hp : p ∈ Sz h d z) :
    mv ρ p ∈ Sz h d z := by
  rw [mem_Sz] at hp ⊢
  simpa [mv, map_sdiff'] using hp

lemma exists_perm {h d z : ℕ} {p q : Finset U × Finset U} (hp : p ∈ Sz h d z)
    (hq : q ∈ Sz h d z) : ∃ ρ : Equiv.Perm U, mv ρ p = q := by
  classical
  rw [mem_Sz] at hp hq
  let χ (r : Finset U × Finset U) (u : U) : Bool × Bool := (decide (u ∈ r.1), decide (u ∈ r.2))
  have hcard : ∀ r : Finset U × Finset U, r.1.card = h → r.2.card = d → (r.2 \ r.1).card = z →
      ∀ b : Bool × Bool, Fintype.card {u // χ r u = b} =
        match b with
        | (true, true) => d - z
        | (true, false) => h - (d - z)
        | (false, true) => z
        | (false, false) => Fintype.card U - h - z := by
    intro r h1 h2 h3 b
    have hi : (r.2 ∩ r.1).card = d - z := by
      have := Finset.card_sdiff_add_card_inter r.2 r.1
      omega
    have h4 : (r.1 \ r.2).card = h - (d - z) := by
      have := Finset.card_sdiff_add_card_inter r.1 r.2
      rw [Finset.inter_comm] at this
      omega
    rw [Fintype.card_subtype]
    obtain ⟨b1, b2⟩ := b
    cases b1 <;> cases b2 <;> simp only
    · have : (Finset.univ.filter fun u => χ r u = (false, false)) = (r.1 ∪ r.2)ᶜ := by
        ext u; simp [χ]
      rw [this, Finset.card_compl]
      have hu : (r.1 ∪ r.2).card = h + z := by
        rw [← Finset.union_sdiff_self_eq_union,
          Finset.card_union_of_disjoint Finset.disjoint_sdiff, h1, h3]
      omega
    · have : (Finset.univ.filter fun u => χ r u = (false, true)) = r.2 \ r.1 := by
        ext u; simp [χ, and_comm]
      rw [this, h3]
    · have : (Finset.univ.filter fun u => χ r u = (true, false)) = r.1 \ r.2 := by
        ext u; simp [χ]
      rw [this, h4]
    · have : (Finset.univ.filter fun u => χ r u = (true, true)) = r.2 ∩ r.1 := by
        ext u; simp [χ, and_comm]
      rw [this, hi]
  have e : ∀ b, {u // χ p u = b} ≃ {u // χ q u = b} := fun b =>
    Fintype.equivOfCardEq (by
      rw [hcard p hp.1 hp.2.1 hp.2.2 b, hcard q hq.1 hq.2.1 hq.2.2 b])
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  have key : ∀ u, χ q (Equiv.ofFiberEquiv e u) = χ p u := fun u => Equiv.ofFiberEquiv_map e u
  have mem : ∀ (s t : Finset U), (∀ u, Equiv.ofFiberEquiv e u ∈ t ↔ u ∈ s) →
      s.map (Equiv.ofFiberEquiv e).toEmbedding = t := by
    intro s t hst
    ext v
    rw [Finset.mem_map_equiv, ← hst, Equiv.apply_symm_apply]
  refine Prod.ext (mem _ _ (fun u => ?_)) (mem _ _ (fun u => ?_))
  · have := congrArg Prod.fst (key u)
    simpa [χ] using this
  · have := congrArg Prod.snd (key u)
    simpa [χ] using this

lemma sum_mv (ρ : Equiv.Perm U) (h d z : ℕ) (f : Finset U × Finset U → ℝ) :
    ∑ p ∈ Sz h d z, f (mv ρ p) = ∑ p ∈ Sz h d z, f p := by
  have hinv : ∀ (σ : Equiv.Perm U) (p : Finset U × Finset U), mv σ.symm (mv σ p) = p := by
    intro σ p
    simp [mv, Finset.map_map]
  refine Finset.sum_bij' (fun p _ => mv ρ p) (fun p _ => mv ρ.symm p)
    (fun p hp => mv_mem ρ hp) (fun p hp => mv_mem ρ.symm hp)
    (fun p _ => hinv ρ p) (fun p _ => ?_) (fun p _ => rfl)
  simpa using hinv ρ.symm p

lemma expect_perm_const {h d z : ℕ} {p : Finset U × Finset U} (hp : p ∈ Sz h d z)
    (f : Finset U × Finset U → ℝ) :
    𝔼 ρ : Equiv.Perm U, f (mv ρ p) = 𝔼 q ∈ Sz h d z, f q := by
  have hconst : ∀ q ∈ Sz h d z,
      (𝔼 ρ : Equiv.Perm U, f (mv ρ q)) = 𝔼 ρ : Equiv.Perm U, f (mv ρ p) := by
    intro q hq
    obtain ⟨σ, hσ⟩ := exists_perm hp hq
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ (fun ρ => ?_)
    have : mv ρ q = mv (ρ * σ) p := by
      rw [← hσ]
      simp only [mv, Finset.map_map]
      rfl
    rw [this]
    rfl
  have h1 : (𝔼 q ∈ Sz h d z, 𝔼 ρ : Equiv.Perm U, f (mv ρ q))
      = 𝔼 ρ : Equiv.Perm U, f (mv ρ p) := by
    rw [Finset.expect_congr rfl hconst, Finset.expect_const ⟨p, hp⟩]
  rw [← h1, Finset.expect_comm]
  have h2 : ∀ ρ : Equiv.Perm U, (𝔼 q ∈ Sz h d z, f (mv ρ q)) = 𝔼 q ∈ Sz h d z, f q := by
    intro ρ
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, sum_mv]
  rw [Finset.expect_congr rfl (fun ρ _ => h2 ρ), Finset.expect_const Finset.univ_nonempty]

lemma expect_embedding {V : Type} [Fintype V] [DecidableEq V] [Nonempty (V ↪ U)]
    {h d z : ℕ} (C0 B0 : Finset V)
    (hC : C0.card = h) (hB : B0.card = d) (hz : (B0 \ C0).card = z)
    (f : Finset U × Finset U → ℝ) :
    𝔼 l : V ↪ U, f (C0.map l, B0.map l) = 𝔼 q ∈ Sz h d z, f q := by
  have hmem : ∀ l : V ↪ U, (C0.map l, B0.map l) ∈ Sz h d z := by
    intro l
    rw [mem_Sz]
    simp [map_sdiff', hC, hB, hz]
  have h1 : ∀ ρ : Equiv.Perm U,
      (𝔼 l : V ↪ U, f (C0.map l, B0.map l))
        = 𝔼 l : V ↪ U, f (mv ρ (C0.map l, B0.map l)) := by
    intro ρ
    symm
    refine Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl V) ρ) _ _ (fun l => ?_)
    have : (Equiv.embeddingCongr (Equiv.refl V) ρ) l = l.trans ρ.toEmbedding := by
      ext v; rfl
    rw [this]
    simp [mv, Finset.map_map]
  calc 𝔼 l : V ↪ U, f (C0.map l, B0.map l)
      = 𝔼 _ρ : Equiv.Perm U, 𝔼 l : V ↪ U, f (C0.map l, B0.map l) :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ = 𝔼 ρ : Equiv.Perm U, 𝔼 l : V ↪ U, f (mv ρ (C0.map l, B0.map l)) :=
        Finset.expect_congr rfl (fun ρ _ => h1 ρ)
    _ = 𝔼 l : V ↪ U, 𝔼 ρ : Equiv.Perm U, f (mv ρ (C0.map l, B0.map l)) :=
        Finset.expect_comm _ _ _
    _ = 𝔼 _l : V ↪ U, 𝔼 q ∈ Sz h d z, f q :=
        Finset.expect_congr rfl (fun l _ => expect_perm_const (hmem l) f)
    _ = 𝔼 q ∈ Sz h d z, f q := Finset.expect_const Finset.univ_nonempty _

/-- Expected value of `f` for a fixed outside count. -/
def alpha (h d : ℕ) (f : Finset U × Finset U → ℝ) (z : ℕ) : ℝ :=
  E (subsetLaw (Finset.univ : Finset U) h) (fun C =>
    E (neighborLaw C d z) (fun B => f (C, B)))

lemma E_hiddenLaw (h d : ℕ) (R : CountLaw d) (f : Finset U × Finset U → ℝ) :
    E (hiddenLaw h d R) f = E R (fun z => alpha h d f z.val) := by
  unfold hiddenLaw alpha
  rw [E_bind]
  simp_rw [E_bind, E_map]
  unfold E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun C _ =>
    Finset.sum_congr rfl (fun B _ => ?_)))
  ring

lemma alpha_eq (h d z : ℕ) (hh : h ≤ Fintype.card U) (hz : z ≤ d) (hdh : d ≤ h)
    (hN : d ≤ Fintype.card U - h) (f : Finset U × Finset U → ℝ) :
    alpha h d f z = 𝔼 q ∈ Sz h d z, f q := by
  classical
  set P := (Finset.univ : Finset U).powersetCard h with hP
  set c1 := h.choose (d - z) with hc1
  set c2 := (Fintype.card U - h).choose z with hc2
  have hc1pos : 0 < c1 := Nat.choose_pos (by omega)
  have hc2pos : 0 < c2 := Nat.choose_pos (by omega)
  have hPpos : 0 < P.card := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ]; exact Nat.choose_pos hh
  have hCc : ∀ C ∈ P, C.card = h := fun C hC => (Finset.mem_powersetCard.mp hC).2
  have hcard1 : ∀ C ∈ P, (C.powersetCard (d - z)).card = c1 := by
    intro C hC; rw [Finset.card_powersetCard, hCc C hC]
  have hcard2 : ∀ C ∈ P, ((Finset.univ \ C).powersetCard z).card = c2 := by
    intro C hC
    rw [Finset.card_powersetCard, Finset.card_univ_diff, hCc C hC]
  -- the sum over pairs (I,O) is a sum over neighbor sets
  have reind : ∀ (g : Finset U × Finset U → ℝ), ∀ C ∈ P,
      ∑ I ∈ C.powersetCard (d - z), ∑ O ∈ (Finset.univ \ C).powersetCard z, g (C, I ∪ O)
        = ∑ B ∈ Finset.univ.filter (fun B : Finset U => B.card = d ∧ (B \ C).card = z),
            g (C, B) := by
    intro g C hC
    rw [← Finset.sum_product']
    have facts : ∀ p ∈ C.powersetCard (d - z) ×ˢ (Finset.univ \ C).powersetCard z,
        (p.1 ∪ p.2) ∩ C = p.1 ∧ (p.1 ∪ p.2) \ C = p.2 ∧ (p.1 ∪ p.2).card = d ∧
          p.2.card = z := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      obtain ⟨⟨hI, hIc⟩, hO, hOc⟩ := hp
      have hOC : ∀ u ∈ p.2, u ∉ C := fun u hu => (Finset.mem_sdiff.mp (hO hu)).2
      have dis : Disjoint p.1 p.2 :=
        Finset.disjoint_left.mpr (fun u hu hu' => hOC u hu' (hI hu))
      refine ⟨?_, ?_, ?_, hOc⟩
      · ext u
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd h2 (hOC u h1)
        · intro h1; exact ⟨Or.inl h1, hI h1⟩
      · ext u
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (hI h1) h2
          · exact h1
        · intro h1; exact ⟨Or.inr h1, hOC u h1⟩
      · rw [Finset.card_union_of_disjoint dis, hIc, hOc]; omega
    refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun B _ => (B ∩ C, B \ C)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, h2, h3, h4⟩ := facts p hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h3, by rw [h2, h4]⟩
    · intro B hB
      rw [Finset.mem_filter] at hB
      obtain ⟨_, hB1, hB2⟩ := hB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, ?_⟩, ?_, hB2⟩
      · have := Finset.card_sdiff_add_card_inter B C
        show (B ∩ C).card = d - z
        omega
      · intro u hu
        rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨Finset.mem_univ _, hu.2⟩
    · intro p hp
      obtain ⟨h1, h2, _, _⟩ := facts p hp
      exact Prod.ext h1 h2
    · intro B _
      show B ∩ C ∪ B \ C = B
      rw [Finset.union_comm, Finset.sdiff_union_inter]
    · intro p _; rfl
  have hSsum : ∀ (g : Finset U × Finset U → ℝ),
      ∑ q ∈ Sz h d z, g q
        = ∑ C ∈ P, ∑ I ∈ C.powersetCard (d - z),
            ∑ O ∈ (Finset.univ \ C).powersetCard z, g (C, I ∪ O) := by
    intro g
    rw [Finset.sum_congr rfl (reind g)]
    unfold Sz
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hP, Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    by_cases hC : C.card = h
    · simp [hC, Finset.sum_filter]
    · simp [hC]
  have hScard : ((Sz h d z : Finset (Finset U × Finset U)).card : ℝ)
      = P.card * (c1 * c2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, hSsum]
    have : ∀ C ∈ P, ∑ I ∈ C.powersetCard (d - z),
        ∑ O ∈ (Finset.univ \ C).powersetCard z, ((1 : ℕ) : ℝ) = (c1 : ℝ) * c2 := by
      intro C hC
      simp [hcard1 C hC, hcard2 C hC]
    rw [Finset.sum_congr rfl this]
    simp
  have inner : ∀ C ∈ P, E (neighborLaw C d z) (fun B => f (C, B))
      = (∑ I ∈ C.powersetCard (d - z),
          ∑ O ∈ (Finset.univ \ C).powersetCard z, f (C, I ∪ O)) / (c1 * c2) := by
    intro C hC
    unfold neighborLaw
    rw [E_bind]
    simp_rw [E_map]
    have k1 : d - z ≤ C.card := by rw [hCc C hC]; omega
    have k2 : z ≤ (Finset.univ \ C).card := by
      rw [Finset.card_univ_diff, hCc C hC]; omega
    unfold subsetLaw
    rw [dif_pos k1, dif_pos k2, E_uniformOfFinset]
    simp_rw [E_uniformOfFinset]
    simp_rw [Finset.expect_eq_sum_div_card]
    rw [← Finset.sum_div, hcard1 C hC, hcard2 C hC, div_div, mul_comm (c2 : ℝ)]
  unfold alpha subsetLaw
  have k0 : h ≤ (Finset.univ : Finset U).card := by simpa using hh
  rw [dif_pos k0, E_uniformOfFinset, ← hP]
  rw [Finset.expect_congr rfl inner, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, hScard, hSsum, ← Finset.sum_div, div_div,
    mul_comm (P.card : ℝ)]

end Sym

/-! ### Resampling and the grouping randomness -/

lemma expect_resample {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (u : ι) (f : (ι → A) → ℝ) :
    𝔼 J : ι → A, f J = 𝔼 J : ι → A, 𝔼 j : A, f (Function.update J u j) := by
  have h : (𝔼 p : (ι → A) × A, f (Function.update p.1 u p.2)) = 𝔼 p : (ι → A) × A, f p.1 := by
    let e : (ι → A) × A → (ι → A) × A := fun p => (Function.update p.1 u p.2, p.1 u)
    have he : Function.Involutive e := by
      intro p
      simp [e]
    exact Fintype.expect_equiv he.toPerm _ _ (fun p => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  rw [h]
  exact Finset.expect_congr rfl (fun J _ => (Finset.expect_const Finset.univ_nonempty _).symm)

lemma expect_perm_eval {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Nonempty A] (r : ι → A) (F : (ι → A) → ℝ) :
    𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r i)) = 𝔼 q : ι → A, F q := by
  have h1 : ∀ r' : ι → A, (𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r i)))
      = 𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r' i)) := by
    intro r'
    refine Fintype.expect_equiv
      (Equiv.piCongrRight (fun i => Equiv.mulRight (Equiv.swap (r i) (r' i)))) _ _ (fun g => ?_)
    congr 1
    funext i
    simp [Equiv.Perm.mul_apply]
  have h2 : ∀ g : ι → Equiv.Perm A, (𝔼 r' : ι → A, F (fun i => g i (r' i))) = 𝔼 q : ι → A, F q :=
    fun g => Fintype.expect_equiv (Equiv.piCongrRight g) _ _ (fun _ => rfl)
  calc 𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r i))
      = 𝔼 _r' : ι → A, 𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r i)) :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ = 𝔼 r' : ι → A, 𝔼 g : ι → Equiv.Perm A, F (fun i => g i (r' i)) :=
        Finset.expect_congr rfl (fun r' _ => h1 r')
    _ = 𝔼 g : ι → Equiv.Perm A, 𝔼 r' : ι → A, F (fun i => g i (r' i)) :=
        Finset.expect_comm _ _ _
    _ = 𝔼 _g : ι → Equiv.Perm A, 𝔼 q : ι → A, F q := Finset.expect_congr rfl (fun g _ => h2 g)
    _ = 𝔼 q : ι → A, F q := Finset.expect_const Finset.univ_nonempty _

lemma expect_comp_fst {ι J K A : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K]
    [Fintype A] [Nonempty J] [Nonempty K] (e : A ≃ J × K) (F : (ι → J) → ℝ) :
    𝔼 q : ι → A, F (fun i => (e (q i)).1) = 𝔼 j : ι → J, F j := by
  have h : (𝔼 q : ι → A, F (fun i => (e (q i)).1))
      = 𝔼 p : (ι → J) × (ι → K), F p.1 :=
    Fintype.expect_equiv ((Equiv.piCongrRight (fun _ => e)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)) _ _ (fun _ => rfl)
  rw [h, ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl (fun j _ => Finset.expect_const Finset.univ_nonempty (F j))

/-! ### The count distributions -/

section Counts

variable (n Δ : ℕ)

/-- First coordinate carrying a one. -/
def firstIdx [NeZero n] (v : Fin n → Bool) : Fin n :=
  if h : ∃ i, v i = true then h.choose else 0

def wsum [NeZero n] (v : Fin n → Bool) (J : Fin n → Fin Δ) : ℕ :=
  ∑ i ∈ Finset.univ.erase (firstIdx n v), if v i = true then (J i).val + 1 else 0

def total (v : Fin n → Bool) (J : Fin n → Fin Δ) : ℕ :=
  ∑ i, if v i = true then (J i).val + 1 else 0

abbrev Nz := {v : Fin n → Bool // v ≠ fun _ => false}

abbrev Om := (Fin Δ ⊕ Nz n) × (Fin n → Fin Δ)

def s0 (b : Bool) (v : Fin n → Bool) : Bool := xor b (parity n v)

def cnt [NeZero n] (b : Bool) (p : Om n Δ) : ℕ :=
  match p.1 with
  | .inl _ => if b then 1 else 0
  | .inr v => wsum n Δ v.1 p.2 + (if s0 n b v.1 then Δ + 1 else 1)

def acc (α : ℕ → ℝ) (b : Bool) : ℝ :=
  𝔼 v : Fin n → Bool, 𝔼 J : Fin n → Fin Δ,
    α ((if s0 n b v then 1 else 0) + total n Δ v J)

def rho : ℝ := ((Δ : ℝ) + 2 ^ n - 1) / (2 ^ n * Δ)

lemma parity_zero : parity n (fun _ => false) = false := by
  unfold parity
  rw [List.ofFn_const]
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

lemma card_Nz : (Fintype.card (Nz n) : ℝ) = 2 ^ n - 1 := by
  have h : Fintype.card (Nz n) = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  rw [h, Nat.cast_sub Nat.one_le_two_pow]
  simp

lemma sum_split_first (hΔ : 1 ≤ Δ) (α : ℕ → ℝ) (w : ℕ) (s : Bool) :
    ∑ j : Fin Δ, α ((if s then 1 else 0) + (w + (j.val + 1)))
      = (∑ j ∈ Finset.range (Δ - 1), α (w + j + 2))
        + α (w + (if s then Δ + 1 else 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => α ((if s then 1 else 0) + (w + (j + 1))))]
  obtain ⟨k, rfl⟩ : ∃ k, Δ = k + 1 := ⟨Δ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  cases s
  · rw [Finset.sum_range_succ']
    simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    congr 1
  · rw [Finset.sum_range_succ]
    simp only [if_true]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => congrArg α (by omega))
    · exact congrArg α (by omega)

lemma inner_split [NeZero n] (hΔ : 1 ≤ Δ) (α : ℕ → ℝ) (b : Bool) (v : Fin n → Bool)
    (hv : v ≠ fun _ => false) :
    (𝔼 J : Fin n → Fin Δ, α ((if s0 n b v then 1 else 0) + total n Δ v J))
      = (𝔼 J : Fin n → Fin Δ, (∑ j ∈ Finset.range (Δ - 1), α (wsum n Δ v J + j + 2)) / Δ)
        + (𝔼 J : Fin n → Fin Δ, α (wsum n Δ v J + (if s0 n b v then Δ + 1 else 1))) / Δ := by
  haveI : Nonempty (Fin Δ) := ⟨⟨0, hΔ⟩⟩
  have hex : ∃ i, v i = true := by
    by_contra h
    apply hv
    funext i
    simpa using fun hi => h ⟨i, hi⟩
  have hu : v (firstIdx n v) = true := by
    unfold firstIdx
    rw [dif_pos hex]
    exact hex.choose_spec
  set u := firstIdx n v with hudef
  rw [expect_resample u]
  have key : ∀ J : Fin n → Fin Δ,
      (𝔼 j : Fin Δ, α ((if s0 n b v then 1 else 0) + total n Δ v (Function.update J u j)))
        = (∑ j ∈ Finset.range (Δ - 1), α (wsum n Δ v J + j + 2)) / Δ
          + α (wsum n Δ v J + (if s0 n b v then Δ + 1 else 1)) / Δ := by
    intro J
    have ht : ∀ j : Fin Δ, total n Δ v (Function.update J u j)
        = wsum n Δ v J + (j.val + 1) := by
      intro j
      unfold total wsum
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), ← hudef]
      congr 1
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · rw [Function.update_self, if_pos hu]
    simp_rw [ht]
    rw [Fintype.expect_eq_sum_div_card, sum_split_first Δ hΔ, Fintype.card_fin, add_div]
  rw [Finset.expect_congr rfl (fun J _ => key J), Finset.expect_add_distrib]
  congr 1
  rw [Finset.expect_div]

lemma decomposition [NeZero n] (hΔ : 1 ≤ Δ) (α : ℕ → ℝ) :
    ∃ F : ℝ, ∀ b, acc n Δ α b = F + rho n Δ * 𝔼 p : Om n Δ, α (cnt n Δ b p) := by
  haveI : Nonempty (Fin Δ) := ⟨⟨0, hΔ⟩⟩
  refine ⟨(∑ v : Nz n, 𝔼 J : Fin n → Fin Δ,
    (∑ j ∈ Finset.range (Δ - 1), α (wsum n Δ v.1 J + j + 2)) / Δ) / 2 ^ n, fun b => ?_⟩
  set H : ℝ := ∑ v : Nz n, 𝔼 J : Fin n → Fin Δ,
    α (wsum n Δ v.1 J + (if s0 n b v.1 then Δ + 1 else 1)) with hH
  set αb : ℝ := α (if b then 1 else 0) with hαb
  have hacc : acc n Δ α b = (αb + ((∑ v : Nz n, 𝔼 J : Fin n → Fin Δ,
      (∑ j ∈ Finset.range (Δ - 1), α (wsum n Δ v.1 J + j + 2)) / Δ) + H / Δ)) / 2 ^ n := by
    unfold acc
    rw [Fintype.expect_eq_sum_div_card]
    have hc : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
    rw [hc, Fintype.sum_eq_add_sum_subtype_ne _ (fun _ : Fin n => false)]
    congr 2
    · have : ∀ J : Fin n → Fin Δ, total n Δ (fun _ => false) J = 0 := by
        intro J; simp [total]
      simp_rw [this]
      rw [Finset.expect_const Finset.univ_nonempty, hαb]
      simp [s0, parity_zero]
    · rw [Finset.sum_congr rfl (fun (v : Nz n) _ => inner_split n Δ hΔ α b v.1 v.2),
        Finset.sum_add_distrib, hH, Finset.sum_div]
  have hΩ : (𝔼 p : Om n Δ, α (cnt n Δ b p))
      = ((Δ : ℝ) * αb + H) / ((Δ : ℝ) + (2 ^ n - 1)) := by
    rw [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_eq_sum_div_card,
      Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, card_Nz]
    congr 2
    · have : ∀ j : Fin Δ, (𝔼 J : Fin n → Fin Δ, α (cnt n Δ b (Sum.inl j, J))) = αb := by
        intro j
        show (𝔼 _J : Fin n → Fin Δ, αb) = αb
        exact Finset.expect_const Finset.univ_nonempty αb
      simp_rw [this]
      simp
  rw [hacc, hΩ]
  unfold rho
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have e1 : (Δ : ℝ) + (2 ^ n - 1) ≠ 0 := by
    intro h; linarith
  have e2 : (Δ : ℝ) + 2 ^ n - 1 = Δ + (2 ^ n - 1) := by ring
  have e3 : (Δ : ℝ) ≠ 0 := by positivity
  have e4 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [e2]
  field_simp
  ring

lemma rho_ge (hΔ : 1 ≤ Δ) : ((2 : ℝ) ^ n)⁻¹ ≤ rho n Δ := by
  unfold rho
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (Δ : ℝ) ≤ Δ + 2 ^ n - 1 := by linarith
  have := mul_le_mul_of_nonneg_right h3 (le_of_lt (lt_of_lt_of_le one_pos h2))
  linarith

def clamp (d z : ℕ) : Fin (d + 1) := ⟨min z d, by omega⟩

def Plaw [NeZero n] [NeZero Δ] (d : ℕ) (b : Bool) : CountLaw d :=
  (PMF.uniformOfFintype (Om n Δ)).map (fun p => clamp d (cnt n Δ b p))

lemma eq_four [NeZero n] [NeZero Δ] (d a : ℕ) (hd : 1 ≤ d) (ha : 2 ≤ a)
    (hΔa : Δ = a * 2 ^ n) :
    EquationFour (a : ℝ) (Plaw n Δ d false) (Plaw n Δ d true) := by
  classical
  have hΔ : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne Δ)
  constructor
  · unfold Plaw
    rw [PMF.toOuterMeasure_map_apply]
    set T : Set (Om n Δ) := Set.range (fun q : Nz n × (Fin n → Fin Δ) => (Sum.inr q.1, q.2))
      with hT
    have hsub : (fun p => clamp d (cnt n Δ false p)) ⁻¹' {z : Fin (d+1) | 0 < z.val} ⊆ T := by
      rintro ⟨j | v, J⟩ hp
      · simp [clamp, cnt] at hp
      · exact ⟨(v, J), rfl⟩
    have hTfin : T = ↑(Finset.univ.image
        (fun q : Nz n × (Fin n → Fin Δ) => ((Sum.inr q.1, q.2) : Om n Δ))) := by
      rw [hT, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hμT : (PMF.uniformOfFintype (Om n Δ)).toOuterMeasure T
        = ((Fintype.card (Nz n × (Fin n → Fin Δ)) : ℕ) : ENNReal)
          / (Fintype.card (Om n Δ) : ENNReal) := by
      rw [PMF.toOuterMeasure_uniformOfFintype_apply]
      congr 2
      refine Fintype.card_congr (Equiv.ofInjective _ ?_).symm
      intro q q' h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2
    have hne : (PMF.uniformOfFintype (Om n Δ)).toOuterMeasure T ≠ ⊤ := by
      rw [hμT]
      refine ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine le_trans (ENNReal.toReal_mono hne
      ((PMF.uniformOfFintype (Om n Δ)).toOuterMeasure.mono hsub)) ?_
    rw [hμT, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, card_Nz, Fintype.card_fin]
    have hK : (0 : ℝ) < Fintype.card (Fin n → Fin Δ) := by
      have : Nonempty (Fin Δ) := ⟨⟨0, hΔ⟩⟩
      exact_mod_cast Fintype.card_pos
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    rw [mul_div_mul_right _ _ hK.ne', div_le_div_iff₀ (by linarith) (by linarith), one_mul]
    have hcast : (Δ : ℝ) = a * 2 ^ n := by rw [hΔa]; push_cast; ring
    rw [hcast]
    nlinarith
  · unfold Plaw
    rw [PMF.toOuterMeasure_apply_eq_one_iff, PMF.support_map]
    rintro z ⟨p, _, rfl⟩
    obtain ⟨j | v, J⟩ := p
    · show 0 < min 1 d
      omega
    · have : 1 ≤ cnt n Δ true (Sum.inr v, J) := by
        unfold cnt
        simp only
        split_ifs <;> omega
      show 0 < min (cnt n Δ true (Sum.inr v, J)) d
      omega

end Counts

/-! ### The local constructions of Alice and Bob -/

section Construct

variable (n Δ k m : ℕ)

abbrev Univ := Fin (4*m) ⊕ (Fin n × Fin (4*m) × Fin Δ)

def C0 (x : UDInput m (n+1)) : Finset (Univ n Δ m) :=
  (x 0)ᶜ.disjSum (Finset.univ.filter (fun p => p.2.1 ∉ x p.1.succ))

variable (hm : m = Δ * k)

/-- Index of the group of the element of rank `r`. -/
def wgt (hm : m = Δ * k) (r : Fin m) : Fin Δ := (finProdFinEquiv.symm (Fin.cast hm r)).1

def grp (hm : m = Δ * k) [NeZero Δ] (Y : Finset (Fin (4*m))) (g : Equiv.Perm (Fin m))
    (e : Fin (4*m)) : Fin Δ :=
  if h : Y.card = m ∧ e ∈ Y then wgt Δ k m hm (g (Y.equivFinOfCardEq h.1 ⟨e, h.2⟩))
  else ⟨0, Nat.pos_of_ne_zero (NeZero.ne Δ)⟩

def B0 [NeZero Δ] (y : UDInput m (n+1)) (g : Fin n → Equiv.Perm (Fin m)) :
    Finset (Univ n Δ m) :=
  (y 0).disjSum (Finset.univ.filter (fun p =>
    p.2.1 ∈ y p.1.succ ∧ p.2.2.val ≤ (grp Δ k m hm (y p.1.succ) (g p.1) p.2.1).val))

lemma card_filter_prod (S : Fin n → Finset (Fin (4*m))) (f : Fin n → Fin (4*m) → Fin Δ) :
    (Finset.univ.filter (fun p : Fin n × Fin (4*m) × Fin Δ =>
      p.2.1 ∈ S p.1 ∧ p.2.2.val ≤ (f p.1 p.2.1).val)).card
      = ∑ i, ∑ e ∈ S i, ((f i e).val + 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ (S i))]
  · refine Finset.sum_congr rfl (fun e he => ?_)
    simp only [he, true_and]
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun c : Fin Δ => c.val ≤ (f i e).val)) = Finset.Iic (f i e) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_Iic, Fin.le_def]
      simp only [Finset.mem_univ, true_and]
    rw [this, Fin.card_Iic]
  · intro e _ he
    simp [he]

lemma card_C0 (x : UDInput m (n+1)) (hx : ∀ i, (x i).card = m) :
    (C0 n Δ m x).card = 3 * m * (1 + n * Δ) := by
  unfold C0
  rw [Finset.card_disjSum, Finset.card_compl, hx 0, Fintype.card_fin]
  have : (Finset.univ.filter (fun p : Fin n × Fin (4*m) × Fin Δ => p.2.1 ∉ x p.1.succ)).card
      = n * (3 * m * Δ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have : ∀ i : Fin n, (∑ q : Fin (4*m) × Fin Δ, if q.1 ∉ x i.succ then 1 else 0)
        = 3 * m * Δ := by
      intro i
      rw [Fintype.sum_prod_type_right]
      have inner : ∀ _c : Fin Δ, (∑ e : Fin (4*m), if e ∉ x i.succ then 1 else 0) = 3 * m := by
        intro _c
        rw [← Finset.card_filter]
        have : (Finset.univ.filter (fun e : Fin (4*m) => e ∉ x i.succ)) = (x i.succ)ᶜ := by
          ext e
          rw [Finset.mem_filter, Finset.mem_compl]
          simp only [Finset.mem_univ, true_and]
        rw [this, Finset.card_compl, hx, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl (fun c _ => inner c), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [this]
  have : 4 * m - m = 3 * m := by omega
  rw [this]
  ring

lemma sum_grp [NeZero Δ] (Y : Finset (Fin (4*m))) (hY : Y.card = m) (g : Equiv.Perm (Fin m)) :
    ∑ e ∈ Y, ((grp Δ k m hm Y g e).val + 1) = k * ∑ j : Fin Δ, (j.val + 1) := by
  rw [← Finset.sum_attach]
  have h1 : ∀ e : {e // e ∈ Y}, (grp Δ k m hm Y g e.1).val + 1
      = (wgt Δ k m hm (g (Y.equivFinOfCardEq hY e))).val + 1 := by
    intro e
    unfold grp
    rw [dif_pos ⟨hY, e.2⟩]
  rw [← Finset.univ_eq_attach, Finset.sum_congr rfl (fun e _ => h1 e)]
  rw [Equiv.sum_comp (Y.equivFinOfCardEq hY) (fun r => (wgt Δ k m hm (g r)).val + 1),
    Equiv.sum_comp g (fun r => (wgt Δ k m hm r).val + 1)]
  have h2 : ∑ r : Fin m, ((wgt Δ k m hm r).val + 1) = ∑ q : Fin Δ × Fin k, (q.1.val + 1) :=
    Fintype.sum_equiv ((finCongr hm).trans finProdFinEquiv.symm) _ _ (fun _ => rfl)
  rw [h2, Fintype.sum_prod_type]
  simp [Finset.mul_sum, mul_add]

lemma card_B0 [NeZero Δ] (y : UDInput m (n+1)) (hy : ∀ i, (y i).card = m)
    (g : Fin n → Equiv.Perm (Fin m)) :
    (B0 n Δ k m hm y g).card = m + n * (k * ∑ j : Fin Δ, (j.val + 1)) := by
  unfold B0
  rw [Finset.card_disjSum, hy 0,
    card_filter_prod n Δ m (fun i => y i.succ)
      (fun i e => grp Δ k m hm (y i.succ) (g i) e)]
  simp only [sum_grp Δ k m hm _ (hy _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

lemma card_sdiff0 [NeZero Δ] (x y : UDInput m (n+1)) (g : Fin n → Equiv.Perm (Fin m)) :
    (B0 n Δ k m hm y g \ C0 n Δ m x).card
      = (x 0 ∩ y 0).card + ∑ i : Fin n, ∑ e ∈ x i.succ ∩ y i.succ,
          ((grp Δ k m hm (y i.succ) (g i) e).val + 1) := by
  have h : B0 n Δ k m hm y g \ C0 n Δ m x
      = (x 0 ∩ y 0).disjSum (Finset.univ.filter (fun p =>
          p.2.1 ∈ x p.1.succ ∩ y p.1.succ ∧
            p.2.2.val ≤ (grp Δ k m hm (y p.1.succ) (g p.1) p.2.1).val)) := by
    ext a
    rcases a with e | p
    · simp [B0, C0, and_comm]
    · simp only [B0, C0, Finset.mem_sdiff, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_inter, not_not]
      tauto
  rw [h, Finset.card_disjSum,
    card_filter_prod n Δ m (fun i => x i.succ ∩ y i.succ)
      (fun i e => grp Δ k m hm (y i.succ) (g i) e)]

end Construct

lemma udPair_card (m : ℕ) (s : Bool) (σ : Equiv.Perm (Fin (4*m))) :
    (udPair m s σ).1.card = m ∧ (udPair m s σ).2.card = m := by
  simp [udPair]

lemma udPair_inter (m : ℕ) (hm1 : 1 ≤ m) (s : Bool) (σ : Equiv.Perm (Fin (4*m))) :
    (udPair m s σ).1 ∩ (udPair m s σ).2
      = if s then {σ ⟨0, by omega⟩} else ∅ := by
  have h : (Finset.univ.map (udLeft m)) ∩ (Finset.univ.map (udRight m s))
      = if s then {(⟨0, by omega⟩ : Fin (4*m))} else ∅ := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      have h1 : z.val = i.val := by rw [← hi]; rfl
      have h2 : z.val = (udRight m s j).val := by rw [hj]
      have h3 : (udRight m s j).val
          = if s = true ∧ j.val = 0 then 0 else m + j.val - (if s then 1 else 0) := rfl
      rw [h3] at h2
      have := i.isLt
      cases s
      · simp at h2; omega
      · simp only [true_and, if_true] at h2 ⊢
        rw [Finset.mem_singleton]
        apply Fin.ext
        show z.val = 0
        split_ifs at h2 <;> omega
    · intro hz
      cases s
      · simp at hz
      · simp only [if_true, Finset.mem_singleton] at hz
        subst hz
        refine ⟨⟨⟨0, hm1⟩, rfl⟩, ⟨0, hm1⟩, ?_⟩
        apply Fin.ext
        show (if true = true ∧ 0 = 0 then 0 else m + 0 - (if true then 1 else 0)) = 0
        simp
  unfold udPair
  simp only
  rw [Finset.map_eq_image, Finset.map_eq_image (f := σ.toEmbedding),
    ← Finset.image_inter _ _ σ.toEmbedding.injective, h]
  cases s <;> simp


/-! ### Assembly -/

lemma expect_parityBits (n : ℕ) (b : Bool) (f : (Fin (n+1) → Bool) → ℝ) :
    E (parityBits (n+1) b) f = 𝔼 v : Fin n → Bool, f (Fin.cons (s0 n b v) v) := by
  unfold parityBits
  rw [E_map, E_uniform]
  have h : ∀ s : Fin (n+1) → Bool,
      (fun i : Fin (n+1) => if i.val = 0 then
        xor b ((List.ofFn s).drop 1 |>.foldl xor false) else s i)
        = Fin.cons (s0 n b (Fin.tail s)) (Fin.tail s) := by
    intro s
    funext i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, if_true, Fin.cons_zero, s0, parity, List.ofFn_succ,
        List.drop_succ_cons, List.drop_zero]
      rfl
    | succ i => simp [Fin.tail]
  simp_rw [h]
  have h2 : (𝔼 s : Fin (n+1) → Bool, f (Fin.cons (s0 n b (Fin.tail s)) (Fin.tail s)))
      = 𝔼 p : Bool × (Fin n → Bool), f (Fin.cons (s0 n b p.2) p.2) := by
    symm
    refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) _ _ (fun p => ?_)
    simp [Fin.consEquiv]
  rw [h2, ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_const Finset.univ_nonempty _

section Main

variable (n Δ k m : ℕ) [NeZero n] [NeZero Δ] (hm : m = Δ * k)
variable {U : Type} [Fintype U] [DecidableEq U]

lemma lifted_acceptance (hm1 : 1 ≤ m) [Nonempty (Univ n Δ m ↪ U)]
    (h d : ℕ) (hhdef : h = 3 * m * (1 + n * Δ))
    (hddef : d = m + n * (k * ∑ j : Fin Δ, (j.val + 1)))
    (hhU : h ≤ Fintype.card U) (hdh : d ≤ h) (hN : d ≤ Fintype.card U - h)
    (π : Protocol (Finset U) (Finset U)) (b : Bool) :
    acceptance (lift (L := Univ n Δ m ↪ U) (G := Fin n → Equiv.Perm (Fin m)) π
        (fun x l => (C0 n Δ m x).map l) (fun y l g => (B0 n Δ k m hm y g).map l))
      (udXorLaw m (n+1) b)
    = acc n Δ (fun z => alpha h d
        (fun p => (π.coinsLaw {c | π.output p.1 p.2 c = true}).toReal)
          (clamp d z).val) b := by
  haveI : NeZero m := ⟨by omega⟩
  set f : Finset U × Finset U → ℝ :=
    fun p => (π.coinsLaw {c | π.output p.1 p.2 c = true}).toReal with hf
  set α : ℕ → ℝ := fun z => alpha h d f (clamp d z).val with hα
  rw [lift_acceptance]
  unfold udXorLaw acc
  rw [E_bind, expect_parityBits]
  refine Finset.expect_congr rfl (fun v _ => ?_)
  set s : Fin (n+1) → Bool := Fin.cons (s0 n b v) v with hs
  rw [E_map, E_uniform]
  have main : ∀ σ : Fin (n+1) → Equiv.Perm (Fin (4*m)),
      (𝔼 l : Univ n Δ m ↪ U, 𝔼 g : Fin n → Equiv.Perm (Fin m),
        f ((C0 n Δ m (fun i => (udPair m (s i) (σ i)).1)).map l,
           (B0 n Δ k m hm (fun i => (udPair m (s i) (σ i)).2) g).map l))
      = 𝔼 J : Fin n → Fin Δ, α ((if s0 n b v then 1 else 0) + total n Δ v J) := by
    intro σ
    set x : UDInput m (n+1) := fun i => (udPair m (s i) (σ i)).1 with hx
    set y : UDInput m (n+1) := fun i => (udPair m (s i) (σ i)).2 with hy
    have hxc : ∀ i, (x i).card = m := fun i => (udPair_card m _ _).1
    have hyc : ∀ i, (y i).card = m := fun i => (udPair_card m _ _).2
    have hint : ∀ i, x i ∩ y i = if s i then {σ i ⟨0, by omega⟩} else ∅ :=
      fun i => udPair_inter m hm1 (s i) (σ i)
    -- rank of the common element
    let r : Fin n → Fin m := fun i =>
      if h : σ i.succ ⟨0, by omega⟩ ∈ y i.succ then
        (y i.succ).equivFinOfCardEq (hyc _) ⟨_, h⟩
      else 0
    let J : (Fin n → Equiv.Perm (Fin m)) → (Fin n → Fin Δ) :=
      fun g i => wgt Δ k m hm (g i (r i))
    have hz : ∀ g, (B0 n Δ k m hm y g \ C0 n Δ m x).card
        = (if s0 n b v then 1 else 0) + total n Δ v (J g) := by
      intro g
      rw [card_sdiff0]
      congr 1
      · rw [hint 0]
        have : s 0 = s0 n b v := by simp [hs]
        rw [this]
        split_ifs <;> simp
      · unfold total
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsi : s i.succ = v i := by simp [hs]
        rw [hint i.succ, hsi]
        by_cases hv : v i = true
        · simp only [hv, if_true, Finset.sum_singleton]
          have hmem : σ i.succ ⟨0, by omega⟩ ∈ y i.succ := by
            have h1 : σ i.succ ⟨0, by omega⟩ ∈ x i.succ ∩ y i.succ := by
              rw [hint i.succ, hsi, if_pos hv]
              exact Finset.mem_singleton_self _
            exact (Finset.mem_inter.mp h1).2
          unfold grp
          rw [dif_pos ⟨hyc _, hmem⟩]
          simp only [J, r, dif_pos hmem]
        · simp [hv]
    rw [Finset.expect_comm]
    have step : ∀ g : Fin n → Equiv.Perm (Fin m),
        (𝔼 l : Univ n Δ m ↪ U, f ((C0 n Δ m x).map l, (B0 n Δ k m hm y g).map l))
          = α ((if s0 n b v then 1 else 0) + total n Δ v (J g)) := by
      intro g
      have hCc : (C0 n Δ m x).card = h := by rw [card_C0 n Δ m x hxc, hhdef]
      have hBc : (B0 n Δ k m hm y g).card = d := by rw [card_B0 n Δ k m hm y hyc g, hddef]
      have hzd : (if s0 n b v then 1 else 0) + total n Δ v (J g) ≤ d := by
        rw [← hz g, ← hBc]
        exact Finset.card_le_card Finset.sdiff_subset
      rw [expect_embedding _ _ hCc hBc (hz g)]
      simp only [hα]
      have : (clamp d ((if s0 n b v then 1 else 0) + total n Δ v (J g))).val
          = (if s0 n b v then 1 else 0) + total n Δ v (J g) := min_eq_left hzd
      rw [this, alpha_eq h d _ hhU hzd hdh hN]
    rw [Finset.expect_congr rfl (fun g _ => step g)]
    haveI : Nonempty (Fin Δ) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne Δ)⟩⟩
    have hΔk : Fin m ≃ Fin Δ × Fin k := (finCongr hm).trans finProdFinEquiv.symm
    have hk : Nonempty (Fin k) := ⟨(hΔk 0).2⟩
    calc 𝔼 g : Fin n → Equiv.Perm (Fin m),
            α ((if s0 n b v then 1 else 0) + total n Δ v (J g))
        = 𝔼 q : Fin n → Fin m, α ((if s0 n b v then 1 else 0)
            + total n Δ v (fun i => wgt Δ k m hm (q i))) :=
          expect_perm_eval r (fun q => α ((if s0 n b v then 1 else 0)
            + total n Δ v (fun i => wgt Δ k m hm (q i))))
      _ = 𝔼 J : Fin n → Fin Δ, α ((if s0 n b v then 1 else 0) + total n Δ v J) :=
          expect_comp_fst ((finCongr hm).trans finProdFinEquiv.symm)
            (fun J => α ((if s0 n b v then 1 else 0) + total n Δ v J))
  rw [Finset.expect_congr rfl (fun σ _ => main σ)]
  exact Finset.expect_const Finset.univ_nonempty _

end Main

end

end CoarseMatching.LowerBound.Dev.L44

namespace CoarseMatching.LowerBound

open CoarseMatching.LowerBound.Dev.L44

theorem chk_lemma_4_4 : ∀ t : ℕ, 2 ≤ t → ∃ C : ℝ, 0 < C ∧
    ∀ a m : ℕ, 2 ≤ a → 1 ≤ m → a*2^(t-1) ∣ m →
      ∃ (d h : ℕ) (P₀ P₁ : CountLaw d),
        1 ≤ d ∧ d ≤ h ∧ (h : ℝ) ≤ C*(a : ℝ)*(m : ℝ) ∧
        EquationFour (a : ℝ) P₀ P₁ ∧
        ∀ (U : Type) [Fintype U] [DecidableEq U], a*h ≤ Fintype.card U →
          ∀ π : Protocol (Finset U) (Finset U),
            π.TranscriptDetermined → OutputSentOn (HiddenInputs h d) π →
            ∃ τ : Protocol (UDInput m t) (UDInput m t),
              τ.TranscriptDetermined ∧ OutputSentOn (UDInputs m t) τ ∧
              Preserves (HiddenInputs h d) (UDInputs m t) π τ ∧
              (2 : ℝ)^(1-(t : ℝ))*hiddenGap h d P₀ P₁ π ≤ udGap m t τ := by
  intro t ht
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨3 * (1 + (n : ℝ) * 2 ^ n), by positivity, ?_⟩
  intro a m ha hm1 hdvd
  rw [Nat.add_sub_cancel] at hdvd
  set Δ := a * 2 ^ n with hΔdef
  obtain ⟨k, hm⟩ := hdvd
  have hΔpos : 0 < Δ := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  haveI : NeZero Δ := ⟨by omega⟩
  set h := 3 * m * (1 + n * Δ) with hhdef
  set d := m + n * (k * ∑ j : Fin Δ, (j.val + 1)) with hddef
  have hd1 : 1 ≤ d := by omega
  have hsum : k * ∑ j : Fin Δ, (j.val + 1) ≤ m * Δ := by
    have h1 : ∑ j : Fin Δ, (j.val + 1) ≤ ∑ _j : Fin Δ, Δ :=
      Finset.sum_le_sum (fun j _ => j.isLt)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    calc k * ∑ j : Fin Δ, (j.val + 1) ≤ k * (Δ * Δ) := Nat.mul_le_mul_left _ h1
      _ = m * Δ := by rw [hm]; ring
  have hdh : d ≤ h := by
    have h1 : n * (k * ∑ j : Fin Δ, (j.val + 1)) ≤ n * (m * Δ) := Nat.mul_le_mul_left _ hsum
    have h2 : h = 3 * m + 3 * (n * (m * Δ)) := by rw [hhdef]; ring
    omega
  refine ⟨d, h, Plaw n Δ d false, Plaw n Δ d true, hd1, hdh, ?_, ?_, ?_⟩
  · have hnat : h ≤ 3 * (1 + n * 2 ^ n) * a * m := by
      have h1 : 1 + n * Δ ≤ (1 + n * 2 ^ n) * a := by
        have : (1 + n * 2 ^ n) * a = a + n * Δ := by rw [hΔdef]; ring
        omega
      calc h = 3 * m * (1 + n * Δ) := hhdef
        _ ≤ 3 * m * ((1 + n * 2 ^ n) * a) := Nat.mul_le_mul_left _ h1
        _ = 3 * (1 + n * 2 ^ n) * a * m := by ring
    exact_mod_cast hnat
  · exact eq_four n Δ d a hd1 ha hΔdef
  · intro U _ _ hU π hTD hOS
    have h2h : 2 * h ≤ Fintype.card U := le_trans (Nat.mul_le_mul_right _ ha) hU
    have hhU : h ≤ Fintype.card U := by omega
    have hN : d ≤ Fintype.card U - h := by omega
    haveI : Nonempty (Univ n Δ m ↪ U) := by
      apply Function.Embedding.nonempty_of_card_le
      have : Fintype.card (Univ n Δ m) = 4 * m + n * (4 * m * Δ) := by
        simp [Univ]
      rw [this]
      have h2 : h = 3 * m + 3 * (n * (m * Δ)) := by rw [hhdef]; ring
      have h3 : n * (4 * m * Δ) = 4 * (n * (m * Δ)) := by ring
      omega
    set fA : UDInput m (n+1) → (Univ n Δ m ↪ U) → Finset U :=
      fun x l => (C0 n Δ m x).map l with hfA
    set fB : UDInput m (n+1) → (Univ n Δ m ↪ U) → (Fin n → Equiv.Perm (Fin m)) → Finset U :=
      fun y l g => (B0 n Δ k m hm y g).map l with hfB
    have hD : ∀ x y, UDInputs m (n+1) x y → ∀ l g, HiddenInputs h d (fA x l) (fB y l g) := by
      intro x y hxy l g
      constructor
      · simp only [hfA, Finset.card_map]
        rw [card_C0 n Δ m x hxy.1]
      · simp only [hfB, Finset.card_map]
        rw [card_B0 n Δ k m hm y hxy.2.1 g]
    refine ⟨lift π fA fB, lift_TD π fA fB hTD, lift_outputSent π fA fB _ _ hD hOS,
      lift_preserves π fA fB _ _ hD, ?_⟩
    set f : Finset U × Finset U → ℝ :=
      fun p => (π.coinsLaw {c | π.output p.1 p.2 c = true}).toReal with hf
    set α : ℕ → ℝ := fun z => alpha h d f (clamp d z).val with hα
    have hacc : ∀ b, acceptance (lift π fA fB) (udXorLaw m (n+1) b) = acc n Δ α b :=
      fun b => lifted_acceptance n Δ k m hm hm1 h d hhdef hddef hhU hdh hN π b
    obtain ⟨F, hF⟩ := decomposition n Δ hΔpos α
    have hP : ∀ b, acceptance π (hiddenLaw h d (Plaw n Δ d b))
        = 𝔼 p : Om n Δ, α (cnt n Δ b p) := by
      intro b
      have h1 : acceptance π (hiddenLaw h d (Plaw n Δ d b))
          = E (hiddenLaw h d (Plaw n Δ d b)) f := rfl
      rw [h1, E_hiddenLaw]
      unfold Plaw
      rw [E_map, E_uniform]
    have hgap : udGap m (n+1) (lift π fA fB)
        = rho n Δ * hiddenGap h d (Plaw n Δ d false) (Plaw n Δ d true) π := by
      unfold udGap hiddenGap gap
      rw [hacc, hacc, hP, hP, hF, hF]
      have hρ : 0 ≤ rho n Δ := le_trans (by positivity) (rho_ge n Δ hΔpos)
      rw [show ∀ p q : ℝ, F + rho n Δ * p - (F + rho n Δ * q) = rho n Δ * (p - q) from
        fun p q => by ring, abs_mul, abs_of_nonneg hρ]
    have hpow : (2 : ℝ) ^ (1 - ((n+1 : ℕ) : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
      have : (1 - ((n+1 : ℕ) : ℝ)) = -(n : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hgap, hpow]
    exact mul_le_mul_of_nonneg_right (rho_ge n Δ hΔpos) (abs_nonneg _)

end CoarseMatching.LowerBound
end

theorem solution : type_of% @CoarseMatching.LowerBound.chk_lemma_4_4 := @CoarseMatching.LowerBound.chk_lemma_4_4
