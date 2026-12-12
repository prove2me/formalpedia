-- Prove2me | solution 1 for VSPSqrt.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:18:54.295257+00:00
-- url     : https://prove2.me/submissions/396b22a3-56bc-4fc5-b90a-e1d38ceca752
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian
import Theorems.hex_e3.hex_2a.Thm_VSPSqrt_raz_upper_bound
import Theorems.hex_15.hex_01.Thm_VSPSqrt_lemma_3_2
import Theorems.hex_15.hex_ad.Thm_VSPSqrt_lemma_3_3
import Theorems.hex_57.hex_2b.Thm_VSPSqrt_lemma_3_5
import Theorems.hex_21.hex_2d.Thm_VSPSqrt_lemma_3_6
import Theorems.hex_bc.hex_37.Thm_VSPSqrt_theorem_3_1

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt.Thm11Aux

/-- The set whose infimum is `R13 n`. -/
def costSet (n : ℕ) : Set ℕ :=
  {c : ℕ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)),
      P.IsMeasurable ∧ P.cost ≤ c ∧ SolvesVSP μ P}

end VSPSqrt.Thm11Aux

namespace VSPSqrt.Thm11Aux.PartP

variable {Ω X Y : Type}

/-- Fix the public coins at `ω` and append the output bit to the transcript. -/
def fixCoins (ω : Ω) : Protocol Ω X Y → Protocol Unit X Y
  | .outA out => .alice (fun _ x => out ω x) (.outA fun _ _ => false) (.outA fun _ _ => true)
  | .outB out => .bob (fun _ y => out ω y) (.outB fun _ _ => false) (.outB fun _ _ => true)
  | .coin s p₀ p₁ => .coin (fun _ => s ω) (fixCoins ω p₀) (fixCoins ω p₁)
  | .alice m p₀ p₁ => .alice (fun _ x => m ω x) (fixCoins ω p₀) (fixCoins ω p₁)
  | .bob m p₀ p₁ => .bob (fun _ y => m ω y) (fixCoins ω p₀) (fixCoins ω p₁)

lemma fixCoins_run (ω : Ω) (P : Protocol Ω X Y) (x : X) (y : Y) :
    (fixCoins ω P).run () x y = P.run ω x y := by
  induction P with
  | outA out => simp only [fixCoins, Protocol.run]; cases out ω x <;> rfl
  | outB out => simp only [fixCoins, Protocol.run]; cases out ω y <;> rfl
  | coin s p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.run, ih₀, ih₁]
  | alice m p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.run, ih₀, ih₁]
  | bob m p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.run, ih₀, ih₁]

lemma fixCoins_cost (ω : Ω) (P : Protocol Ω X Y) : (fixCoins ω P).cost ≤ P.cost + 1 := by
  induction P with
  | outA out => simp [fixCoins, Protocol.cost]
  | outB out => simp [fixCoins, Protocol.cost]
  | coin s p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.cost]; omega
  | alice m p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.cost]; omega
  | bob m p₀ p₁ ih₀ ih₁ => simp only [fixCoins, Protocol.cost]; omega

lemma fixCoins_oit (ω : Ω) (P : Protocol Ω X Y) : (fixCoins ω P).OutputInTranscript := by
  induction P with
  | outA out => exact ⟨⟨false, fun _ _ => rfl⟩, ⟨true, fun _ _ => rfl⟩⟩
  | outB out => exact ⟨⟨false, fun _ _ => rfl⟩, ⟨true, fun _ _ => rfl⟩⟩
  | coin s p₀ p₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | alice m p₀ p₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | bob m p₀ p₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩

/-- A cost-zero protocol's output, for each fixed coin, depends on only one input. -/
lemma cost_zero_dich (P : Protocol Ω X Y) (h : P.cost = 0) (ω : Ω) :
    (∀ x x' y, P.run ω x y = P.run ω x' y) ∨ (∀ x y y', P.run ω x y = P.run ω x y') := by
  induction P with
  | outA out => exact Or.inr fun x y y' => rfl
  | outB out => exact Or.inl fun x x' y => rfl
  | coin s p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.cost] at h
    cases hs : s ω with
    | false =>
      rcases ih₀ (by omega) with h' | h'
      · exact Or.inl fun x x' y => by simp only [Protocol.run, hs]; exact h' x x' y
      · exact Or.inr fun x y y' => by simp only [Protocol.run, hs]; exact h' x y y'
    | true =>
      rcases ih₁ (by omega) with h' | h'
      · exact Or.inl fun x x' y => by simp only [Protocol.run, hs]; exact h' x x' y
      · exact Or.inr fun x y y' => by simp only [Protocol.run, hs]; exact h' x y y'
  | alice m p₀ p₁ _ _ => simp [Protocol.cost] at h
  | bob m p₀ p₁ _ _ => simp [Protocol.cost] at h


lemma single_mem_sphere (n : ℕ) (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : Vec n) ∈ Sphere n := by
  simp

lemma halfSpace (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    ∃ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 ∧ Module.finrank ℝ Hᗮ = n / 2 ∧
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : Vec n) ∈ H ∧
      (EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) : Vec n) ∈ Hᗮ := by
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  let v : Fin (n / 2) → Vec n := fun i => EuclideanSpace.single (Fin.castLE hle i) (1 : ℝ)
  have hv : v = ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) ∘ Fin.castLE hle := by
    funext i; simp [v]
  have hLI : LinearIndependent ℝ v := by
    rw [hv]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp _
      (Fin.castLE_injective hle)
  refine ⟨Submodule.span ℝ (Set.range v), ?_, ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card hLI]; simp
  · have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
    rw [finrank_euclideanSpace_fin, finrank_span_eq_card hLI, Fintype.card_fin] at this
    obtain ⟨j, rfl⟩ := hn
    omega
  · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have hsub : Submodule.span ℝ (Set.range v) ≤
        (ℝ ∙ (EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) : Vec n))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [v, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
      have : (⟨n - 1, by omega⟩ : Fin n) ≠ Fin.castLE hle i := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [this]
    have := hsub hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]; exact this

lemma ennreal_contra (a b c d a' b' : ENNReal) (ha : a + a' = 1) (hb : b + b' = 1)
    (ha' : a' ≤ 1 / 3) (hb' : b' ≤ 1 / 3) (hc : c ≤ 1 / 3) (hd : d ≤ 1 / 3)
    (h : a + b ≤ c + d) : False := by
  have h1 : (2 : ENNReal) ≤ 1 / 3 + 1 / 3 + (1 / 3 + 1 / 3) :=
    calc (2 : ENNReal) = (a + a') + (b + b') := by rw [ha, hb]; norm_num
      _ = (a + b) + (a' + b') := by ring
      _ ≤ (c + d) + (a' + b') := by gcongr
      _ ≤ 1 / 3 + 1 / 3 + (1 / 3 + 1 / 3) := by gcongr
  have h2 : (1 / 3 : ENNReal) + 1 / 3 + (1 / 3 + 1 / 3) < 2 := by
    simp only [ENNReal.div_add_div_same]
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

variable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

lemma fixCoins_meas (ω : Ω) (P : Protocol Ω X Y) (hP : P.IsMeasurable) :
    (fixCoins ω P).IsMeasurable := by
  induction P with
  | outA out =>
    refine ⟨?_, measurable_const, measurable_const⟩
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_const.prodMk measurable_snd)
  | outB out =>
    refine ⟨?_, measurable_const, measurable_const⟩
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_const.prodMk measurable_snd)
  | coin s p₀ p₁ ih₀ ih₁ => exact ⟨measurable_const, ih₀ hP.2.1, ih₁ hP.2.2⟩
  | alice m p₀ p₁ ih₀ ih₁ =>
    exact ⟨hP.1.comp (measurable_const.prodMk measurable_snd), ih₀ hP.2.1, ih₁ hP.2.2⟩
  | bob m p₀ p₁ ih₀ ih₁ =>
    exact ⟨hP.1.comp (measurable_const.prodMk measurable_snd), ih₀ hP.2.1, ih₁ hP.2.2⟩

/-- Monotonicity of rectangle partitions in the bit budget. -/
def RectPartition.mono {d d' : ℕ} (T : RectPartition X Y d) (h : d ≤ d') :
    RectPartition X Y d' :=
  { T with card_le := T.card_le.trans (Nat.pow_le_pow_right (by norm_num) h) }

/-- Build a rectangle partition from a family indexed by a finite type. -/
noncomputable def ofFintype {d : ℕ} (ι : Type) [Fintype ι] (hcard : Fintype.card ι ≤ 2 ^ d)
    (A : ι → Set X) (B : ι → Set Y) (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i)) (hu : ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i) :
    RectPartition X Y d where
  m := Fintype.card ι
  card_le := hcard
  A i := A ((Fintype.equivFin ι).symm i)
  B i := B ((Fintype.equivFin ι).symm i)
  measurableSet_A i := hA _
  measurableSet_B i := hB _
  existsUnique x y := by
    obtain ⟨i, hi, huniq⟩ := hu x y
    refine ⟨Fintype.equivFin ι i, by simpa using hi, fun j hj => ?_⟩
    have := huniq _ hj
    rw [← this]; simp

lemma exists_partition_cost (D : Protocol Unit X Y) (hD : D.IsMeasurable)
    (hout : D.OutputInTranscript) :
    ∃ T : RectPartition X Y D.cost, ∀ i, ∃ b : Bool, ∀ x ∈ T.A i, ∀ y ∈ T.B i,
      D.run () x y = b := by
  induction D with
  | outA out =>
    obtain ⟨b, hb⟩ := hout
    refine ⟨ofFintype Unit (by simp [Protocol.cost]) (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
      (fun x y => ⟨(), by simp, fun _ _ => rfl⟩), fun i => ⟨b, fun x _ y _ => hb () x⟩⟩
  | outB out =>
    obtain ⟨b, hb⟩ := hout
    refine ⟨ofFintype Unit (by simp [Protocol.cost]) (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
      (fun x y => ⟨(), by simp, fun _ _ => rfl⟩), fun i => ⟨b, fun x _ y _ => hb () y⟩⟩
  | coin s p₀ p₁ ih₀ ih₁ =>
    cases hs : s () with
    | false =>
      obtain ⟨T, hT⟩ := ih₀ hD.2.1 hout.1
      refine ⟨RectPartition.mono T (le_max_left _ _), fun i => ?_⟩
      obtain ⟨b, hb⟩ := hT i
      exact ⟨b, fun x hx y hy => by simp only [Protocol.run, hs]; exact hb x hx y hy⟩
    | true =>
      obtain ⟨T, hT⟩ := ih₁ hD.2.2 hout.2
      refine ⟨RectPartition.mono T (le_max_right _ _), fun i => ?_⟩
      obtain ⟨b, hb⟩ := hT i
      exact ⟨b, fun x hx y hy => by simp only [Protocol.run, hs]; exact hb x hx y hy⟩
  | alice m p₀ p₁ ih₀ ih₁ =>
    obtain ⟨T₀, hT₀⟩ := ih₀ hD.2.1 hout.1
    obtain ⟨T₁, hT₁⟩ := ih₁ hD.2.2 hout.2
    have hm : Measurable (Function.uncurry m) := hD.1
    have hS1 : MeasurableSet {x | m () x = true} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true)
    have hS0 : MeasurableSet {x | m () x = false} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
    have hcard : Fintype.card (Fin T₀.m ⊕ Fin T₁.m) ≤ 2 ^ (1 + max p₀.cost p₁.cost) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      have h0 := T₀.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left p₀.cost p₁.cost))
      have h1 := T₁.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right p₀.cost p₁.cost))
      rw [pow_add]; omega
    refine ⟨ofFintype (Fin T₀.m ⊕ Fin T₁.m) hcard
      (Sum.elim (fun i => T₀.A i ∩ {x | m () x = false}) (fun i => T₁.A i ∩ {x | m () x = true}))
      (Sum.elim T₀.B T₁.B)
      (fun i => by
        cases i with
        | inl i => exact (T₀.measurableSet_A i).inter hS0
        | inr i => exact (T₁.measurableSet_A i).inter hS1)
      (fun i => by
        cases i with
        | inl i => exact T₀.measurableSet_B i
        | inr i => exact T₁.measurableSet_B i)
      (fun x y => ?_), fun i => ?_⟩
    · cases hx : m () x with
      | false =>
        obtain ⟨i, hi, hu⟩ := T₀.existsUnique x y
        refine ⟨Sum.inl i, ⟨⟨hi.1, hx⟩, hi.2⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact congrArg Sum.inl (hu j ⟨hj.1.1, hj.2⟩)
        | inr j => exact absurd (hj.1.2.symm.trans hx) (by simp)
      | true =>
        obtain ⟨i, hi, hu⟩ := T₁.existsUnique x y
        refine ⟨Sum.inr i, ⟨⟨hi.1, hx⟩, hi.2⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact absurd (hj.1.2.symm.trans hx) (by simp)
        | inr j => exact congrArg Sum.inr (hu j ⟨hj.1.1, hj.2⟩)
    · change Fin (Fintype.card (Fin T₀.m ⊕ Fin T₁.m)) at i
      generalize hk : (Fintype.equivFin (Fin T₀.m ⊕ Fin T₁.m)).symm i = k
      cases k with
      | inl k =>
        obtain ⟨b, hb⟩ := hT₀ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [ofFintype, hk, Sum.elim_inl] at hx hy
        have h2 : m () x = false := hx.2
        simp only [Protocol.run]
        rw [if_neg (by simp [h2])]
        exact hb x hx.1 y hy
      | inr k =>
        obtain ⟨b, hb⟩ := hT₁ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [ofFintype, hk, Sum.elim_inr] at hx hy
        simp only [Protocol.run]
        rw [if_pos (show m () x = true from hx.2)]
        exact hb x hx.1 y hy
  | bob m p₀ p₁ ih₀ ih₁ =>
    obtain ⟨T₀, hT₀⟩ := ih₀ hD.2.1 hout.1
    obtain ⟨T₁, hT₁⟩ := ih₁ hD.2.2 hout.2
    have hm : Measurable (Function.uncurry m) := hD.1
    have hS1 : MeasurableSet {y | m () y = true} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true)
    have hS0 : MeasurableSet {y | m () y = false} :=
      (hm.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
    have hcard : Fintype.card (Fin T₀.m ⊕ Fin T₁.m) ≤ 2 ^ (1 + max p₀.cost p₁.cost) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      have h0 := T₀.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left p₀.cost p₁.cost))
      have h1 := T₁.card_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right p₀.cost p₁.cost))
      rw [pow_add]; omega
    refine ⟨ofFintype (Fin T₀.m ⊕ Fin T₁.m) hcard
      (Sum.elim T₀.A T₁.A)
      (Sum.elim (fun i => T₀.B i ∩ {y | m () y = false}) (fun i => T₁.B i ∩ {y | m () y = true}))
      (fun i => by
        cases i with
        | inl i => exact T₀.measurableSet_A i
        | inr i => exact T₁.measurableSet_A i)
      (fun i => by
        cases i with
        | inl i => exact (T₀.measurableSet_B i).inter hS0
        | inr i => exact (T₁.measurableSet_B i).inter hS1)
      (fun x y => ?_), fun i => ?_⟩
    · cases hy : m () y with
      | false =>
        obtain ⟨i, hi, hu⟩ := T₀.existsUnique x y
        refine ⟨Sum.inl i, ⟨hi.1, ⟨hi.2, hy⟩⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact congrArg Sum.inl (hu j ⟨hj.1, hj.2.1⟩)
        | inr j => exact absurd (hj.2.2.symm.trans hy) (by simp)
      | true =>
        obtain ⟨i, hi, hu⟩ := T₁.existsUnique x y
        refine ⟨Sum.inr i, ⟨hi.1, ⟨hi.2, hy⟩⟩, fun j hj => ?_⟩
        cases j with
        | inl j => exact absurd (hj.2.2.symm.trans hy) (by simp)
        | inr j => exact congrArg Sum.inr (hu j ⟨hj.1, hj.2.1⟩)
    · change Fin (Fintype.card (Fin T₀.m ⊕ Fin T₁.m)) at i
      generalize hk : (Fintype.equivFin (Fin T₀.m ⊕ Fin T₁.m)).symm i = k
      cases k with
      | inl k =>
        obtain ⟨b, hb⟩ := hT₀ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [ofFintype, hk, Sum.elim_inl] at hx hy
        have h2 : m () y = false := hy.2
        simp only [Protocol.run]
        rw [if_neg (by simp [h2])]
        exact hb x hx y hy.1
      | inr k =>
        obtain ⟨b, hb⟩ := hT₁ k
        refine ⟨b, fun x hx y hy => ?_⟩
        simp only [ofFintype, hk, Sum.elim_inr] at hx hy
        simp only [Protocol.run]
        rw [if_pos (show m () y = true from hy.2)]
        exact hb x hx y hy.1

end VSPSqrt.Thm11Aux.PartP

namespace VSPSqrt.Thm11Aux

open PartP

theorem measurable_run {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Protocol Ω X Y) (hP : P.IsMeasurable) :
    Measurable (fun p : Ω × X × Y => P.run p.1 p.2.1 p.2.2) := by
  induction P with
  | outA out =>
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  | outB out =>
    exact (hP : Measurable (Function.uncurry out)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  | coin s p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | s p.1 = true} :=
      (hP.1.comp measurable_fst) (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)
  | alice m p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | m p.1 p.2.1 = true} :=
      (hP.1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)
  | bob m p₀ p₁ ih₀ ih₁ =>
    have hs : MeasurableSet {p : Ω × X × Y | m p.1 p.2.2 = true} :=
      (hP.1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        (measurableSet_singleton true)
    exact Measurable.ite hs (ih₁ hP.2.2) (ih₀ hP.2.1)

theorem derand {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Protocol Ω X Y) (hP : P.IsMeasurable) (ω : Ω) :
    ∃ D : Protocol Unit X Y, D.IsMeasurable ∧ D.cost ≤ P.cost + 1 ∧ D.OutputInTranscript ∧
      ∀ x y, D.run () x y = P.run ω x y :=
  ⟨fixCoins ω P, fixCoins_meas ω P hP, fixCoins_cost ω P, fixCoins_oit ω P,
    fixCoins_run ω P⟩

theorem exists_partition {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (D : Protocol Unit X Y) (hD : D.IsMeasurable) (hout : D.OutputInTranscript) (d : ℕ)
    (hd : D.cost ≤ d) :
    ∃ T : RectPartition X Y d, ∀ i, ∃ b : Bool, ∀ x ∈ T.A i, ∀ y ∈ T.B i, D.run () x y = b := by
  obtain ⟨T, hT⟩ := exists_partition_cost D hD hout
  exact ⟨RectPartition.mono T hd, hT⟩


theorem one_le_cost (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) : 1 ≤ P.cost := by
  by_contra hc
  have h0 : P.cost = 0 := by omega
  obtain ⟨H, hH, hH', hxH, hx'H⟩ := halfSpace n hn h2
  let x : Sphere n := ⟨_, single_mem_sphere n ⟨0, by omega⟩⟩
  let x' : Sphere n := ⟨_, single_mem_sphere n ⟨n - 1, by omega⟩⟩
  have hm : ∀ (a : Sphere n) (K : Submodule ℝ (Vec n)), Measurable fun ω => P.run ω a K :=
    fun a K => (measurable_run P hP).comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (a, K)))
  let S : Sphere n → Submodule ℝ (Vec n) → Set Ω := fun a K => {ω | P.run ω a K = true}
  have hS : ∀ a K, MeasurableSet (S a K) := fun a K => (hm a K) (measurableSet_singleton true)
  have key : ∀ a K, μ (S a K) + μ {ω | P.run ω a K = false} = 1 := by
    intro a K
    have hc : {ω | P.run ω a K = false} = (S a K)ᶜ := by
      ext ω; simp [S]
    rw [hc, measure_add_measure_compl (hS a K), measure_univ]
  have h1 := (hs x H hH).1 hxH
  have h2' := (hs x' Hᗮ hH').1 hx'H
  have hxHpp : (x : Vec n) ∈ Hᗮᗮ := by rw [Submodule.orthogonal_orthogonal]; exact hxH
  have h3 := (hs x Hᗮ hH').2 hxHpp
  have h4 := (hs x' H hH).2 hx'H
  have hineq : μ (S x H) + μ (S x' Hᗮ) ≤ μ (S x Hᗮ) + μ (S x' H) := by
    rw [← measure_union_add_inter _ (hS x' Hᗮ), ← measure_union_add_inter _ (hS x' H)]
    refine add_le_add (measure_mono ?_) (measure_mono ?_)
    · intro ω hω
      simp only [S, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      rcases cost_zero_dich P h0 ω with h | h
      · rw [h x x' H] at hω; rw [h x x' Hᗮ]; tauto
      · rw [h x H Hᗮ, h x' Hᗮ H] at hω; tauto
    · intro ω hω
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      rcases cost_zero_dich P h0 ω with h | h
      · rw [h x x' H] at hω; rw [h x x' Hᗮ]; tauto
      · rw [h x H Hᗮ, h x' Hᗮ H] at hω; tauto
  exact ennreal_contra _ _ _ _ _ _ (key x H) (key x' Hᗮ) h1 h2' h3 h4 hineq

end VSPSqrt.Thm11Aux

namespace VSPSqrt.Thm11Aux

namespace PartN

/-- Alice sends the bits `fs`, then Bob outputs `g bits y`. -/
def sendList {X Y : Type} : List (X → Bool) → (List Bool → Y → Bool) → Protocol Unit X Y
  | [], g => .outB (fun _ y => g [] y)
  | f :: fs, g => .alice (fun _ x => f x) (sendList fs (fun v => g (false :: v)))
      (sendList fs (fun v => g (true :: v)))

lemma sendList_run {X Y : Type} (fs : List (X → Bool)) :
    ∀ (g : List Bool → Y → Bool) (x : X) (y : Y),
      (sendList fs g).run () x y = g (fs.map (fun f => f x)) y := by
  induction fs with
  | nil => intro g x y; rfl
  | cons f fs ih =>
    intro g x y
    simp only [sendList, Protocol.run, ih, List.map_cons]
    cases f x <;> rfl

lemma sendList_cost {X Y : Type} (fs : List (X → Bool)) :
    ∀ g : List Bool → Y → Bool, (sendList fs g).cost = fs.length := by
  induction fs with
  | nil => intro g; rfl
  | cons f fs ih => intro g; simp [sendList, Protocol.cost, ih]; omega

lemma sendList_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (fs : List (X → Bool)) (hf : ∀ f ∈ fs, Measurable f) :
    ∀ g : List Bool → Y → Bool, (∀ v, Measurable (g v)) → (sendList fs g).IsMeasurable := by
  induction fs with
  | nil =>
    intro g hg
    exact (hg []).comp measurable_snd
  | cons f fs ih =>
    intro g hg
    refine ⟨(hf f (by simp)).comp measurable_snd, ?_, ?_⟩
    · exact ih (fun f' hf' => hf f' (by simp [hf'])) _ (fun v => hg _)
    · exact ih (fun f' hf' => hf f' (by simp [hf'])) _ (fun v => hg _)

lemma measurable_starProj (n : ℕ) :
    @Measurable _ _ _ (borel (Vec n →L[ℝ] Vec n))
      (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma measurable_bob (n : ℕ) (c : Vec n) :
    Measurable (fun H : Submodule ℝ (Vec n) => decide ((1 : ℝ) / 2 ≤ ‖H.starProjection c‖)) := by
  let _ : MeasurableSpace (Vec n →L[ℝ] Vec n) := borel _
  have : BorelSpace (Vec n →L[ℝ] Vec n) := ⟨rfl⟩
  have h1 : Measurable (fun L : Vec n →L[ℝ] Vec n => ‖L c‖) :=
    (continuous_norm.comp (ContinuousLinearMap.apply ℝ (Vec n) c).continuous).measurable
  have h2 : Measurable (fun H : Submodule ℝ (Vec n) => ‖H.starProjection c‖) :=
    h1.comp (measurable_starProj n)
  apply measurable_to_bool
  have : (fun H : Submodule ℝ (Vec n) => decide ((1 : ℝ) / 2 ≤ ‖H.starProjection c‖)) ⁻¹' {true}
      = {H | (1 : ℝ) / 2 ≤ ‖H.starProjection c‖} := by ext H; simp
  rw [this]
  exact measurableSet_le measurable_const h2

/-- Threshold bits. -/
noncomputable def bits (n : ℕ) : List (Sphere n → Bool) :=
  ((List.finRange n).product (List.range (4 * n + 1))).map
    (fun p x => decide ((-1 : ℝ) + (p.2 : ℝ) / (2 * n) ≤ (x : Vec n) p.1))

lemma bits_meas (n : ℕ) : ∀ f ∈ bits n, Measurable f := by
  intro f hf
  simp only [bits, List.mem_map] at hf
  obtain ⟨p, -, rfl⟩ := hf
  apply measurable_to_bool
  have : (fun x : Sphere n => decide ((-1 : ℝ) + (p.2 : ℝ) / (2 * n) ≤ (x : Vec n) p.1)) ⁻¹'
      {true} = {x : Sphere n | (-1 : ℝ) + (p.2 : ℝ) / (2 * n) ≤ (x : Vec n) p.1} := by
    ext x; simp
  rw [this]
  refine measurableSet_le measurable_const ?_
  exact ((PiLp.continuous_apply 2 _ p.1).comp continuous_subtype_val).measurable

lemma coord_close (n : ℕ) (hn : 1 ≤ n) (x x' : Sphere n)
    (h : (bits n).map (fun f => f x) = (bits n).map (fun f => f x')) (i : Fin n) :
    |(x : Vec n) i - (x' : Vec n) i| < 1 / (2 * n) := by
  rw [List.map_eq_map_iff] at h
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have hbd : ∀ z : Sphere n, |(z : Vec n) i| ≤ 1 := by
    intro z
    have := PiLp.norm_apply_le (p := 2) (z : Vec n) i
    rw [Real.norm_eq_abs] at this
    simpa [norm_eq_of_mem_sphere z] using this
  -- key claim: for u v on sphere with equal bits, v_i < u_i + 1/(2n)
  have key : ∀ u v : Sphere n, (∀ f ∈ bits n, f u = f v) →
      (v : Vec n) i < (u : Vec n) i + 1 / (2 * n) := by
    intro u v huv
    by_contra hcon
    push Not at hcon
    set j := ⌊((v : Vec n) i + 1) * (2 * n)⌋₊ with hj
    have hv1 := hbd v
    have hu1 := hbd u
    have hvi : -1 ≤ (v : Vec n) i := by linarith [neg_abs_le ((v : Vec n) i)]
    have hvi' : (v : Vec n) i ≤ 1 := le_of_abs_le hv1
    have hnn : 0 ≤ ((v : Vec n) i + 1) * (2 * n) := mul_nonneg (by linarith) hn'.le
    have hj1 : (j : ℝ) ≤ ((v : Vec n) i + 1) * (2 * n) := Nat.floor_le hnn
    have hj2 : ((v : Vec n) i + 1) * (2 * n) < j + 1 := Nat.lt_floor_add_one _
    have hjr : j < 4 * n + 1 := by
      have : (j : ℝ) ≤ 4 * n := by nlinarith
      have : j ≤ 4 * n := by exact_mod_cast this
      omega
    have hmem : (fun x : Sphere n => decide ((-1 : ℝ) + (j : ℝ) / (2 * n) ≤ (x : Vec n) i))
        ∈ bits n := by
      simp only [bits, List.mem_map]
      exact ⟨(i, j), by simp [hjr], rfl⟩
    have heq := huv _ hmem
    have hA : (-1 : ℝ) + (j : ℝ) / (2 * n) ≤ (v : Vec n) i := by
      have : (j : ℝ) / (2 * n) ≤ (v : Vec n) i + 1 := by rw [div_le_iff₀ hn']; linarith
      linarith
    have hB : ¬ ((-1 : ℝ) + (j : ℝ) / (2 * n) ≤ (u : Vec n) i) := by
      push Not
      have : (v : Vec n) i + 1 - 1 / (2 * n) < (j : ℝ) / (2 * n) := by
        rw [lt_div_iff₀ hn']
        have : (1 : ℝ) / (2 * n) * (2 * n) = 1 := by field_simp
        nlinarith
      linarith
    simp only [hA, hB, decide_true, decide_false] at heq
    exact absurd heq (by decide)
  rw [abs_lt]
  constructor
  · have := key x x' h; linarith
  · have := key x' x (fun f hf => (h f hf).symm); linarith

lemma close (n : ℕ) (hn : 1 ≤ n) (x x' : Sphere n)
    (h : (bits n).map (fun f => f x) = (bits n).map (fun f => f x')) :
    ‖(x : Vec n) - x'‖ < 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ‖(x : Vec n) - x'‖ ^ 2 < (1 / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hlt : ∑ i : Fin n, ((x : Vec n) - x') i ^ 2 < ∑ _i : Fin n, (1 / (2 * (n : ℝ))) ^ 2 := by
      have : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine Finset.sum_lt_sum_of_nonempty this fun i _ => ?_
      have hc := coord_close n hn x x' h i
      have : ((x : Vec n) - x') i = (x : Vec n) i - (x' : Vec n) i := by simp
      rw [this, ← sq_abs]
      exact pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
    refine lt_of_lt_of_le hlt ?_
    have : ∑ _i : Fin n, (1 / (2 * (n : ℝ))) ^ 2 = (n : ℝ) * (1 / (2 * (n : ℝ))) ^ 2 := by simp
    rw [this]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) * (1 / (2 * (n : ℝ))) ^ 2 = 1 / (4 * n) := by field_simp; ring
      _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      _ = (1 / 2) ^ 2 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- A point of the sphere with the given bits (or `0`). -/
noncomputable def rep (n : ℕ) (v : List Bool) : Vec n :=
  open Classical in if h : ∃ x : Sphere n, (bits n).map (fun f => f x) = v then (h.choose : Vec n) else 0

noncomputable def bobOut (n : ℕ) (v : List Bool) (H : Submodule ℝ (Vec n)) : Bool :=
  decide ((1 : ℝ) / 2 ≤ ‖H.starProjection (rep n v)‖)

noncomputable def quantProt (n : ℕ) : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)) :=
  sendList (bits n) (bobOut n)

lemma quantProt_run (n : ℕ) (hn : 1 ≤ n) (x : Sphere n) (H : Submodule ℝ (Vec n)) :
    ((x : Vec n) ∈ H → (quantProt n).run () x H = true) ∧
    ((x : Vec n) ∈ Hᗮ → (quantProt n).run () x H = false) := by
  have hex : ∃ x' : Sphere n, (bits n).map (fun f => f x') = (bits n).map (fun f => f x) :=
    ⟨x, rfl⟩
  set x' := hex.choose with hx'
  have hspec : (bits n).map (fun f => f x') = (bits n).map (fun f => f x) := hex.choose_spec
  have hrep : rep n ((bits n).map (fun f => f x)) = (x' : Vec n) := by
    simp only [rep]; rw [dif_pos hex]
  have hcl : ‖(x : Vec n) - x'‖ < 1 / 2 := close n hn x x' hspec.symm
  have hrun : (quantProt n).run () x H =
      decide ((1 : ℝ) / 2 ≤ ‖H.starProjection (x' : Vec n)‖) := by
    simp only [quantProt, sendList_run, bobOut, hrep]
  have hP : ‖H.starProjection ((x : Vec n) - x')‖ ≤ ‖(x : Vec n) - x'‖ :=
    Submodule.norm_starProjection_apply_le H _
  have hx1 : ‖(x : Vec n)‖ = 1 := norm_eq_of_mem_sphere x
  constructor
  · intro hxH
    rw [hrun, decide_eq_true_iff]
    have h1 : H.starProjection (x : Vec n) = x := Submodule.starProjection_eq_self_iff.mpr hxH
    have h2 : ‖H.starProjection (x : Vec n)‖ ≤ ‖H.starProjection (x' : Vec n)‖ +
        ‖H.starProjection ((x : Vec n) - x')‖ := by
      rw [map_sub]
      exact norm_le_insert' _ _
    rw [h1, hx1] at h2
    linarith
  · intro hxH
    rw [hrun, decide_eq_false_iff_not, not_le]
    have h1 : H.starProjection (x : Vec n) = 0 := (Submodule.starProjection_apply_eq_zero_iff H).mpr hxH
    have h2 : ‖H.starProjection (x' : Vec n)‖ ≤ ‖H.starProjection (x : Vec n)‖ +
        ‖H.starProjection ((x : Vec n) - x')‖ := by
      rw [map_sub]
      have := norm_sub_le (H.starProjection (x : Vec n)) (H.starProjection (x : Vec n) -
        H.starProjection (x' : Vec n))
      simpa using this
    rw [h1, norm_zero] at h2
    linarith

end PartN

theorem costSet_nonempty (n : ℕ) (hn : 1 ≤ n) : (costSet n).Nonempty := by
  refine ⟨(PartN.bits n).length, Unit, inferInstance, Measure.dirac (), inferInstance,
    PartN.quantProt n, ?_, ?_, ?_⟩
  · exact PartN.sendList_meas _ (PartN.bits_meas n) _ fun v => PartN.measurable_bob n _
  · exact (PartN.sendList_cost _ _).le
  · intro x H _
    have h := PartN.quantProt_run n hn x H
    constructor
    · intro hx
      have : {ω : Unit | (PartN.quantProt n).run ω x H = false} = ∅ := by
        ext ω; cases ω; simp [h.1 hx]
      rw [this]; simp
    · intro hx
      have : {ω : Unit | (PartN.quantProt n).run ω x H = true} = ∅ := by
        ext ω; cases ω; simp [h.2 hx]
      rw [this]; simp

end VSPSqrt.Thm11Aux

namespace VSPSqrt.Thm11Aux.PartA

lemma rpow_half (n k : ℕ) : (n : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt n ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

lemma pow_div_fact (k : ℕ) : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
  have := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg _) k
  rwa [← Real.exp_one_pow] at this

lemma case1 (A C1 s : ℝ) (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hs : 0 < s) (d k : ℕ)
    (hkd : k * k ≤ d) :
    A ^ k / ((k.factorial : ℝ) * s ^ k) *
        (C1 ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k)
      ≤ (2 * A * C1 * d / s) ^ k := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkd' : (k : ℝ) ^ 2 ≤ d := by rw [sq]; exact_mod_cast hkd
  have hsk : (0 : ℝ) < s ^ k := pow_pos hs k
  have : A ^ k / ((k.factorial : ℝ) * s ^ k) *
        (C1 ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k)
      = (A * C1 * ((d : ℝ) + (k : ℝ) ^ 2) / s) ^ k := by
    rw [div_pow, mul_pow, mul_pow]; field_simp
  rw [this]
  apply pow_le_pow_left₀
  · exact div_nonneg (mul_nonneg (mul_nonneg hA hC1) (by positivity)) hs.le
  apply div_le_div_of_nonneg_right _ hs.le
  have : A * C1 * ((d : ℝ) + (k : ℝ) ^ 2) ≤ A * C1 * (2 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hC1)
  linarith

lemma case2 (A C2 s : ℝ) (hA : 0 ≤ A) (hC2 : 0 ≤ C2) (hs : 0 < s) (d k : ℕ) (hk : 1 ≤ k)
    (hkd : k ≤ d) (hdk : d < k * k) :
    A ^ k / ((k.factorial : ℝ) * s ^ k) * (C2 ^ k * ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2))
      ≤ (4 * Real.exp 1 * A * C2 * d / s) ^ k := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hsk : (0 : ℝ) < s ^ k := pow_pos hs k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2) ≤ (2 * d * Real.sqrt (2 * d)) ^ k := by
    calc ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2) ≤ (2 * (d : ℝ)) ^ ((3 : ℝ) * k / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = (2 * d * Real.sqrt (2 * d)) ^ k := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) * k / 2 = (3 / 2) * k by ring,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
          congr 1
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one]
  have h2 : Real.sqrt (2 * d) ≤ 2 * k := by
    have : (2 : ℝ) * d ≤ (2 * k) ^ 2 := by
      have : (d : ℝ) ≤ k * k := by exact_mod_cast hdk.le
      nlinarith
    calc Real.sqrt (2 * d) ≤ Real.sqrt ((2 * k) ^ 2) := Real.sqrt_le_sqrt this
      _ = 2 * k := Real.sqrt_sq (by positivity)
  have hak : 0 ≤ A ^ k / ((k.factorial : ℝ) * s ^ k) :=
    div_nonneg (pow_nonneg hA k) (mul_pos hf hsk).le
  calc _ ≤ A ^ k / ((k.factorial : ℝ) * s ^ k) * (C2 ^ k * (2 * d * (2 * k)) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ hak
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC2 k)
        refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * 2 * A * C2 * d / s) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        simp only [mul_pow, div_pow]; field_simp
    _ ≤ (2 * 2 * A * C2 * d / s) ^ k * Real.exp 1 ^ k :=
        mul_le_mul_of_nonneg_left (pow_div_fact k)
          (pow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hC2)
            hd0.le) hs.le) k)
    _ = _ := by rw [← mul_pow]; ring

end VSPSqrt.Thm11Aux.PartA

namespace VSPSqrt.Thm11Aux

open PartA in
theorem adv_small : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, ∀ n : ℕ, Even n → N0 ≤ n → ∀ d : ℕ, 1 ≤ d →
    (d : ℝ) ≤ c0 * Real.sqrt n →
    ∀ D : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)), D.IsMeasurable → D.cost ≤ d →
      D.OutputInTranscript →
      adv n (fun q => if D.run () q.1 q.2 then (1 : ℝ) else -1) < 1 / 6 := by
  obtain ⟨C1, hC1, h31⟩ := theorem_3_1
  obtain ⟨C2, hC2, h36⟩ := lemma_3_6
  have hA : 0 ≤ 2 * Real.exp 1 * Real.sqrt 6 := by positivity
  have hK1 : 0 ≤ 2 * (2 * Real.exp 1 * Real.sqrt 6) * C1 :=
    mul_nonneg (by positivity) hC1.le
  have hK2 : 0 ≤ 4 * Real.exp 1 * (2 * Real.exp 1 * Real.sqrt 6) * C2 :=
    mul_nonneg (by positivity) hC2.le
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 2 * (2 * Real.exp 1 * Real.sqrt 6) * C1 +
      4 * Real.exp 1 * (2 * Real.exp 1 * Real.sqrt 6) * C2 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hK_def]; linarith
  have hc0 : 0 < 1 / (12 * (K + 1)) := by
    apply div_pos one_pos; linarith
  refine ⟨1 / (12 * (K + 1)), hc0, 10000, ?_⟩
  intro n hn hN d hd hdc D hDm hDc hDo
  have hn4 : 4 ≤ n := by omega
  have hs100 : 100 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (10000 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hs : 0 < Real.sqrt n := by linarith
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  -- c0 * K ≤ 1/12 and c0 ≤ 1/12
  have hKc : K * (1 / (12 * (K + 1))) ≤ 1 / 12 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hc12 : 1 / (12 * (K + 1)) ≤ 1 / 12 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hr : K * d / Real.sqrt n ≤ 1 / 12 := by
    rw [div_le_iff₀ hs]
    calc K * d ≤ K * (1 / (12 * (K + 1)) * Real.sqrt n) := mul_le_mul_of_nonneg_left hdc hK
      _ = (K * (1 / (12 * (K + 1)))) * Real.sqrt n := by ring
      _ ≤ 1 / 12 * Real.sqrt n := mul_le_mul_of_nonneg_right hKc hs.le
  have hr0 : 0 ≤ K * d / Real.sqrt n := div_nonneg (mul_nonneg hK hd0) hs.le
  obtain ⟨T, hT⟩ := exists_partition D hDm hDo d hDc
  have h33 := lemma_3_3 n d d hn hn4 hd T
    (fun q => if D.run () q.1 q.2 then (1 : ℝ) else -1) (by
      intro i; obtain ⟨b, hb⟩ := hT i
      refine ⟨if b then 1 else -1, by cases b <;> simp, fun x hx H hH => ?_⟩
      show (if D.run () x H then (1 : ℝ) else -1) = _
      rw [hb x hx H hH])
  have hterm : ∀ k ∈ Finset.Icc 1 d,
      |∫ q, (if D.run () q.1 q.2 then (1 : ℝ) else -1) * Kk n k q.1 q.2 ∂(mu0 n)| ≤
        (K * d / Real.sqrt n) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h35 := lemma_3_5 n k d hn hn4 hk.1 D hDm hDc hDo
    rw [rpow_half] at h35
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hak : 0 ≤ (2 * Real.exp 1 * Real.sqrt 6) ^ k /
        ((k.factorial : ℝ) * Real.sqrt n ^ k) :=
      div_nonneg (pow_nonneg hA k) (mul_pos hf (pow_pos hs k)).le
    rcases le_or_gt (k * k) d with hkk | hkk
    · have hPB : partitionBound n k d ≤ ENNReal.ofReal
          (C1 ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k) := by
        unfold partitionBound
        exact iSup_le fun T' => ENNReal.ofReal_le_ofReal (h31 n d k hk.1 T')
      have := h35.trans (mul_le_mul_right hPB _)
      rw [← ENNReal.ofReal_mul hak, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hak (mul_nonneg (mul_nonneg (pow_nonneg hC1.le k) hf.le)
          (pow_nonneg (by positivity) k)))] at this
      refine this.trans ((case1 _ C1 _ hA hC1.le hs d k hkk).trans
        (pow_le_pow_left₀ ?_ ?_ k))
      · exact div_nonneg (mul_nonneg hK1 hd0) hs.le
      · apply div_le_div_of_nonneg_right _ hs.le
        apply mul_le_mul_of_nonneg_right _ hd0
        rw [hK_def]; linarith
    · have hPB : partitionBound n k d ≤ ENNReal.ofReal
          (C2 ^ k * ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2)) := (h36 n k hk.1).2 d
      have := h35.trans (mul_le_mul_right hPB _)
      rw [← ENNReal.ofReal_mul hak, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hak (mul_nonneg (pow_nonneg hC2.le k)
          (Real.rpow_nonneg (by positivity) _)))] at this
      refine this.trans ((case2 _ C2 _ hA hC2.le hs d k hk.1 hk.2 hkk).trans
        (pow_le_pow_left₀ ?_ ?_ k))
      · exact div_nonneg (mul_nonneg hK2 hd0) hs.le
      · apply div_le_div_of_nonneg_right _ hs.le
        apply mul_le_mul_of_nonneg_right _ hd0
        rw [hK_def]
        have : 4 * Real.exp 1 * (2 * Real.exp 1 * Real.sqrt 6) * C2 =
          4 * Real.exp 1 * (2 * Real.exp 1 * Real.sqrt 6) * C2 := rfl
        linarith
  have hsum : ∑ k ∈ (Finset.Icc 1 d).filter Odd,
      |∫ q, (if D.run () q.1 q.2 then (1 : ℝ) else -1) * Kk n k q.1 q.2 ∂(mu0 n)| ≤ 1 / 11 := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 d,
          |∫ q, (if D.run () q.1 q.2 then (1 : ℝ) else -1) * Kk n k q.1 q.2 ∂(mu0 n)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 d, (K * d / Real.sqrt n) ^ k := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.Ico 1 (d + 1), (K * d / Real.sqrt n) ^ k := by
          congr 1
      _ ≤ (K * d / Real.sqrt n) ^ 1 / (1 - K * d / Real.sqrt n) :=
          geom_sum_Ico_le_of_lt_one hr0 (by linarith)
      _ ≤ 1 / 11 := by
          rw [pow_one, div_le_iff₀ (by linarith)]; linarith
  have htail : Real.sqrt (2 ^ d * aCoef n (d + 1)) ≤ 1 / 10 := by
    have ha := (lemma_3_2 n hn hn4).2.2.2.2.2 (d + 1) (by omega)
    push_cast at ha
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have hb0 : 0 ≤ 2 * ((d : ℝ) + 1) / ((n : ℝ) - 1) := div_nonneg (by positivity) hn1.le
    have hb : 2 * (2 * ((d : ℝ) + 1) / ((n : ℝ) - 1)) ≤ 1 / 100 := by
      rw [← mul_div_assoc, div_le_iff₀ hn1]
      have hds : (d : ℝ) ≤ Real.sqrt n / 12 := by
        calc (d : ℝ) ≤ 1 / (12 * (K + 1)) * Real.sqrt n := hdc
          _ ≤ 1 / 12 * Real.sqrt n := mul_le_mul_of_nonneg_right hc12 hs.le
          _ = Real.sqrt n / 12 := by ring
      nlinarith
    have : 2 ^ d * aCoef n (d + 1) ≤ 1 / 100 := by
      calc 2 ^ d * aCoef n (d + 1)
          ≤ 2 ^ d * (2 * ((d : ℝ) + 1) / ((n : ℝ) - 1)) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
        _ ≤ 2 ^ (d + 1) * (2 * ((d : ℝ) + 1) / ((n : ℝ) - 1)) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
              (pow_nonneg hb0 _)
        _ = (2 * (2 * ((d : ℝ) + 1) / ((n : ℝ) - 1))) ^ (d + 1) := (mul_pow _ _ _).symm
        _ ≤ 2 * (2 * ((d : ℝ) + 1) / ((n : ℝ) - 1)) :=
            pow_le_of_le_one (by positivity) (by linarith) (by omega)
        _ ≤ 1 / 100 := hb
    calc Real.sqrt _ ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt this
      _ = 1 / 10 := by
        rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine lt_of_le_of_lt h33 (lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left hsum (by norm_num))
    (mul_le_mul_of_nonneg_left htail (by norm_num))) ?_)
  norm_num

end VSPSqrt.Thm11Aux

namespace VSPSqrt.Thm11Aux.PartM

variable {n : ℕ}

instance (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by unfold gaussVec; infer_instance

lemma measurable_starProj :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma measurable_starProj_perp :
    Measurable (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) := by
  have : (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) =
      fun H => 1 - H.starProjection := by
    funext H; exact Submodule.starProjection_orthogonal' H
  rw [this]
  exact measurable_const.sub measurable_starProj

/-- normalized projection -/
noncomputable def phi (L : Vec n →L[ℝ] Vec n) (g : Vec n) : Vec n := ‖L g‖⁻¹ • L g

lemma measurable_phi : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => phi p.1 p.2) := by
  have h : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    (isBoundedBilinearMap_apply.continuous).measurable
  unfold phi
  exact (h.norm.inv).smul h

lemma measurableSet_sphere : MeasurableSet (Sphere n : Set (Vec n)) :=
  Metric.isClosed_sphere.measurableSet

/-- A measurable retraction onto the sphere. -/
noncomputable def retr (x0 : Sphere n) (y : Vec n) : Sphere n :=
  haveI := Classical.dec; if h : y ∈ Sphere n then ⟨y, h⟩ else x0

lemma measurable_retr (x0 : Sphere n) : Measurable (retr x0) := by
  unfold retr
  classical
  exact Measurable.dite (s := (Sphere n : Set (Vec n))) (f := id) measurable_id
    (g := fun _ => x0) measurable_const measurableSet_sphere

lemma retr_coe (x0 : Sphere n) (x : Sphere n) : retr x0 (x : Vec n) = x := by
  simp [retr]

lemma integral_sphereLaw (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (t : Sphere n → ℝ)
    (ht : Measurable t) :
    ∫ x, t x ∂(sphereLaw n V) =
      ∫ g, (Sphere n : Set (Vec n)).indicator (fun y => t (retr x0 y))
        (phi V.starProjection g) ∂(gaussVec n) := by
  unfold sphereLaw
  have h2 := integral_subtype_comap (μ := (gaussVec n).map
      (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g)) measurableSet_sphere
      (fun y => t (retr x0 y))
  simp only [retr_coe] at h2
  rw [h2, ← integral_indicator measurableSet_sphere]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [integral_map hφ.aemeasurable]
  · rfl
  · exact ((ht.comp (measurable_retr x0)).indicator measurableSet_sphere).aestronglyMeasurable

/-- Gaussian measure of a proper subspace vanishes. -/
lemma gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L = gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0


lemma measurableSet_notLI (k : ℕ) :
    MeasurableSet {G : Fin k → Vec n | ¬ LinearIndependent ℝ G} :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vec n) (ι := Fin k)).measurableSet.compl

lemma finrank_vec : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

lemma span_ne_top_of_lt {k : ℕ} (hk : k < n) (g : Fin k → Vec n) (hg : LinearIndependent ℝ g) :
    Submodule.span ℝ (Set.range g) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_eq_card hg
  rw [h, finrank_top, finrank_vec, Fintype.card_fin] at h1
  omega

lemma ae_linearIndependent : ∀ k : ℕ, k ≤ n →
    ∀ᵐ G ∂(Measure.pi fun _ : Fin k => gaussVec n), LinearIndependent ℝ G := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun G => linearIndependent_empty_type
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [ae_iff] at ih' ⊢
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec n) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussVec n) 0
    set B := {G : Fin (k + 1) → Vec n | ¬ LinearIndependent ℝ G}
    set C := e.symm ⁻¹' B
    have hC : MeasurableSet C := e.symm.measurable (measurableSet_notLI (k + 1))
    have hB : B = e ⁻¹' C := by
      simp [C, Set.preimage_preimage]
    rw [hB, hmp.measure_preimage_equiv, Measure.prod_apply_symm hC]
    rw [lintegral_eq_zero_iff']
    · rw [Filter.EventuallyEq, ae_iff] at *
      refine measure_mono_null ?_ ih'
      intro g hg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hg ⊢
      intro hgi
      apply hg
      have hslice : (fun x => (x, g)) ⁻¹' C ⊆ (Submodule.span ℝ (Set.range g) : Set (Vec n)) := by
        intro a ha
        simp only [Set.mem_preimage, C, B, Set.mem_ofPred_eq] at ha
        have he : e.symm (a, g) = Fin.cons a g := by
          ext1 j
          refine Fin.cases ?_ ?_ j
          · simp [e]
          · intro j; simp [e]
        rw [he, linearIndependent_finCons] at ha
        by_contra hna
        exact ha ⟨hgi, hna⟩
      exact measure_mono_null hslice
        (gaussVec_submodule_eq_zero _ (span_ne_top_of_lt (by omega) g hgi))
    · exact (measurable_measure_prodMk_right hC).aemeasurable


/-- The Gram formula for the projection onto the span of `G`. -/
noncomputable def projFormula {k : ℕ} (G : Fin k → Vec n) : Vec n →L[ℝ] Vec n :=
  ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j) • (innerSL ℝ (G j)).smulRight (G i)

lemma projFormula_apply {k : ℕ} (G : Fin k → Vec n) (x : Vec n) :
    projFormula G x = ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) • G i := by
  simp [projFormula, mul_smul]

lemma projFormula_eq {k : ℕ} (G : Fin k → Vec n) (hG : LinearIndependent ℝ G) :
    (Submodule.span ℝ (Set.range G)).starProjection = projFormula G := by
  have hdet : (Matrix.gram ℝ G).det ≠ 0 := (Matrix.det_gram_ne_zero_iff_linearIndependent).mpr hG
  have hmul : Matrix.gram ℝ G * (Matrix.gram ℝ G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  ext1 x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [projFormula_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      rw [inner_sub_left, projFormula_apply, sum_inner]
      simp_rw [sum_inner, inner_smul_left]
      have key : ∀ j, ∑ i, (Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G i) (G l) =
          if l = j then 1 else 0 := by
        intro j
        have := congrFun (congrFun hmul l) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.gram_apply, real_inner_comm (G l) (G i)]
        ring
      have : ∑ i, ∑ j, (starRingEnd ℝ) ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) *
          inner ℝ (G i) (G l) = ∑ j, inner ℝ (G j) x * (if l = j then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← key j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [conj_trivial]
        ring
      rw [this]
      simp [real_inner_comm]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

lemma measurable_projFormula (k : ℕ) :
    Measurable (fun G : Fin k → Vec n => projFormula G) := by
  have hgram : Continuous (fun G : Fin k → Vec n => Matrix.gram ℝ G) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.gram_apply]
    exact (continuous_apply i).inner (continuous_apply j)
  have hinv : ∀ i j, Measurable (fun G : Fin k → Vec n => (Matrix.gram ℝ G)⁻¹ i j) := by
    intro i j
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hgram.matrix_det.measurable.inv).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hgram.matrix_adjugate)).measurable
  unfold projFormula
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine (hinv i j).smul ?_
  apply Continuous.measurable
  have h1 : Continuous fun G : Fin k → Vec n => innerSL ℝ (G j) :=
    (innerSL ℝ).continuous.comp (continuous_apply j)
  exact (ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)).continuous₂.comp₂ h1 (continuous_apply i)
    |>.congr fun G => rfl

/-- The span map. -/
noncomputable def spanMap {k : ℕ} (G : Fin k → Vec n) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ (Set.range G)

lemma aemeasurable_spanMap (k : ℕ) (hk : k ≤ n) :
    AEMeasurable (fun G : Fin k → Vec n => spanMap G)
      (Measure.pi fun _ : Fin k => gaussVec n) := by
  classical
  let f' : (Fin k → Vec n) → Submodule ℝ (Vec n) :=
    fun G => if LinearIndependent ℝ G then spanMap G else ⊥
  have hsp : Measurable (fun G => (f' G).starProjection) := by
    have : (fun G => (f' G).starProjection) = fun G =>
        if LinearIndependent ℝ G then projFormula G else 0 := by
      funext G
      by_cases h : LinearIndependent ℝ G
      · simp only [f', if_pos h, spanMap]; exact projFormula_eq G h
      · simp only [f', if_neg h]; exact Submodule.starProjection_bot
    rw [this]
    exact Measurable.ite (measurableSet_notLI k).of_compl (measurable_projFormula k)
      measurable_const
  have hf' : Measurable f' := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap f' (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
      H.starProjection) (borel _)) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hsp
  refine ⟨f', hf', ?_⟩
  filter_upwards [ae_linearIndependent k hk] with G hG
  simp [f', hG]

instance grassLaw_prob (n : ℕ) : IsProbabilityMeasure (grassLaw n) := by
  unfold grassLaw
  exact Measure.isProbabilityMeasure_map (aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _))


lemma phi_mem_sphere (V : Submodule ℝ (Vec n)) (g : Vec n) (hg : g ∉ Vᗮ) :
    phi V.starProjection g ∈ (Sphere n : Set (Vec n)) := by
  have h0 : V.starProjection g ≠ 0 := fun h => hg ((Submodule.starProjection_apply_eq_zero_iff V).mp h)
  rw [mem_sphere_zero_iff_norm, phi, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

lemma phi_mem (V : Submodule ℝ (Vec n)) (g : Vec n) : phi V.starProjection g ∈ V :=
  V.smul_mem _ (V.starProjection_apply_mem g)

lemma measurable_sphereInt {α : Type} [MeasurableSpace α] (x0 : Sphere n)
    (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hV : Measurable (fun H => (V H).starProjection))
    (F : α × Sphere n × Submodule ℝ (Vec n) → ℝ) (hF : Measurable F) :
    Measurable (fun p : α × Submodule ℝ (Vec n) => ∫ x, F (p.1, x, p.2) ∂(sphereLaw n (V p.2))) := by
  have hrw : (fun p : α × Submodule ℝ (Vec n) => ∫ x, F (p.1, x, p.2) ∂(sphereLaw n (V p.2))) =
      fun p => ∫ g, (Sphere n : Set (Vec n)).indicator (fun y => F (p.1, retr x0 y, p.2))
        (phi (V p.2).starProjection g) ∂(gaussVec n) := by
    funext p
    exact integral_sphereLaw x0 (V p.2) (fun x => F (p.1, x, p.2))
      (hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  rw [hrw]
  have hΦ : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
      phi (V q.1.2).starProjection q.2) := by
    have h1 : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n => q.1.2) :=
      measurable_snd.comp measurable_fst
    have h2 : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
        ((V q.1.2).starProjection, q.2)) := (hV.comp h1).prodMk measurable_snd
    have h3 := (measurable_phi (n := n)).comp h2
    exact h3
  have hG : Measurable (fun r : (α × Submodule ℝ (Vec n)) × Vec n =>
      (Set.univ ×ˢ (Sphere n : Set (Vec n))).indicator
        (fun r : (α × Submodule ℝ (Vec n)) × Vec n => F (r.1.1, retr x0 r.2, r.1.2)) r) := by
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod measurableSet_sphere)
    exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_retr x0).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hK : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
      (Sphere n : Set (Vec n)).indicator (fun y => F (q.1.1, retr x0 y, q.1.2))
        (phi (V q.1.2).starProjection q.2)) := by
    have hc := hG.comp (measurable_fst.prodMk hΦ)
    convert hc using 1
    funext q
    simp only [Function.comp_apply]
    by_cases h : phi (V q.1.2).starProjection q.2 ∈ (Sphere n : Set (Vec n))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by simpa using h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa using h)]
  exact (hK.stronglyMeasurable.integral_prod_right' (ν := gaussVec n)).measurable

lemma abs_sphereInt_le (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (t : Sphere n → ℝ)
    (ht : Measurable t) (hb : ∀ x, |t x| ≤ 1) : |∫ x, t x ∂(sphereLaw n V)| ≤ 1 := by
  rw [integral_sphereLaw x0 V t ht]
  have := norm_integral_le_of_norm_le_const (μ := gaussVec n) (C := 1)
    (f := fun g => (Sphere n : Set (Vec n)).indicator (fun y => t (retr x0 y))
        (phi V.starProjection g)) (Filter.Eventually.of_forall fun g => by
      simp only [Real.norm_eq_abs]
      by_cases h : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
      · rw [Set.indicator_of_mem h]; exact hb _
      · rw [Set.indicator_of_notMem h]; simp)
  simpa using this

lemma sphereInt_ge (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) (t : Sphere n → ℝ)
    (ht : Measurable t) (hb : ∀ x, |t x| ≤ 1) (c : ℝ)
    (hc : ∀ x : Sphere n, (x : Vec n) ∈ V → c ≤ t x) : c ≤ ∫ x, t x ∂(sphereLaw n V) := by
  rw [integral_sphereLaw x0 V t ht]
  have hnull : gaussVec n (Vᗮ : Set (Vec n)) = 0 :=
    gaussVec_submodule_eq_zero _ (by rwa [Ne, Submodule.orthogonal_eq_top_iff])
  have hae : ∀ᵐ g ∂(gaussVec n), c ≤ (Sphere n : Set (Vec n)).indicator
      (fun y => t (retr x0 y)) (phi V.starProjection g) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro g hg
    by_contra hgV
    apply hg
    have hS := phi_mem_sphere V g hgV
    rw [Set.indicator_of_mem hS]
    have : retr x0 (phi V.starProjection g) = ⟨_, hS⟩ := by unfold retr; rw [dif_pos hS]
    rw [this]
    exact hc _ (phi_mem V g)
  have hint : Integrable (fun g => (Sphere n : Set (Vec n)).indicator
      (fun y => t (retr x0 y)) (phi V.starProjection g)) (gaussVec n) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun g => ?_)
    · exact (((ht.comp (measurable_retr x0)).indicator measurableSet_sphere).comp
        (measurable_phi.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      by_cases h : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
      · rw [Set.indicator_of_mem h]; exact hb _
      · rw [Set.indicator_of_notMem h]; simp
  have := integral_mono_ae (integrable_const c) hint hae
  simpa using this


lemma sphereLaw_finite (V : Submodule ℝ (Vec n)) : IsFiniteMeasure (sphereLaw n V) := by
  unfold sphereLaw
  constructor
  rw [(MeasurableEmbedding.subtype_coe measurableSet_sphere).comap_apply]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)

lemma measurable_sphereInt' (x0 : Sphere n) (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hV : Measurable (fun H => (V H).starProjection))
    (F : Sphere n × Submodule ℝ (Vec n) → ℝ) (hF : Measurable F) :
    Measurable (fun H => ∫ x, F (x, H) ∂(sphereLaw n (V H))) := by
  have h := measurable_sphereInt (α := Unit) x0 V hV (fun p => F (p.2.1, p.2.2))
    (hF.comp measurable_snd)
  have h2 : Measurable (fun H : Submodule ℝ (Vec n) => ((), H)) :=
    measurable_const.prodMk measurable_id
  have h3 := h.comp h2
  exact h3

lemma measurable_Vsel (yes : Bool) :
    Measurable (fun H : Submodule ℝ (Vec n) => (if yes then H else Hᗮ).starProjection) := by
  cases yes
  · simpa using (measurable_starProj_perp (n := n))
  · simpa using (measurable_starProj (n := n))

section main

variable {Ω : Type} [MeasurableSpace Ω]

/-- The `±1` output. -/
noncomputable def sgnRun (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)))
    (p : Ω × Sphere n × Submodule ℝ (Vec n)) : ℝ :=
  if P.run p.1 p.2.1 p.2.2 then 1 else -1

lemma measurable_sgnRun (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) : Measurable (sgnRun P) := by
  have hm := measurable_run P hP
  unfold sgnRun
  exact Measurable.ite (hm (measurableSet_singleton true)) measurable_const measurable_const

lemma abs_sgnRun_le (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (p) :
    |sgnRun P p| ≤ 1 := by
  unfold sgnRun; split_ifs <;> simp

/-- Inner (sphere) integral. -/
noncomputable def hInner (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (yes : Bool)
    (p : Ω × Submodule ℝ (Vec n)) : ℝ :=
  ∫ x, sgnRun P (p.1, x, p.2) ∂(sphereLaw n (if yes then p.2 else p.2ᗮ))

lemma measurable_hInner (x0 : Sphere n) (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (yes : Bool) : Measurable (hInner P yes) :=
  measurable_sphereInt x0 (fun H => if yes then H else Hᗮ) (measurable_Vsel yes) _
    (measurable_sgnRun P hP)

lemma abs_hInner_le (x0 : Sphere n) (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (yes : Bool) (p) : |hInner P yes p| ≤ 1 :=
  abs_sphereInt_le x0 _ _ ((measurable_sgnRun P hP).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))) fun _ => abs_sgnRun_le P _

/-- The promise mean of the coin-fixed protocol. -/
noncomputable def pmω (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (yes : Bool) (ω : Ω) : ℝ :=
  promiseMean n yes (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1)

lemma pmω_eq (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (yes : Bool) (ω : Ω) :
    pmω P yes ω = ∫ H, hInner P yes (ω, H) ∂(grassLaw n) := rfl

lemma integrable_pmω (x0 : Sphere n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable) (yes : Bool) :
    Integrable (pmω P yes) μ := by
  have hm : Measurable (pmω P yes) := by
    have := ((measurable_hInner x0 P hP yes).stronglyMeasurable.integral_prod_right'
      (ν := grassLaw n)).measurable
    exact this
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [pmω_eq]
  have := norm_integral_le_of_norm_le_const (μ := grassLaw n) (C := 1)
    (f := fun H => hInner P yes (ω, H))
    (Filter.Eventually.of_forall fun H => by
      rw [Real.norm_eq_abs]; exact abs_hInner_le x0 P hP yes _)
  simpa using this

/-- The averaged output. -/
noncomputable def Psi (μ : Measure Ω) (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)))
    (q : Sphere n × Submodule ℝ (Vec n)) : ℝ :=
  ∫ ω, sgnRun P (ω, q) ∂μ

lemma measurable_Psi (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable) :
    Measurable (Psi μ P) :=
  ((measurable_sgnRun P hP).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

lemma abs_Psi_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (q) : |Psi μ P q| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun ω => sgnRun P (ω, q))
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_sgnRun_le P _)
  simpa [Psi] using this

lemma integral_pmω (x0 : Sphere n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable) (yes : Bool) :
    ∫ ω, pmω P yes ω ∂μ = promiseMean n yes (Psi μ P) := by
  simp_rw [pmω_eq]
  have hint : Integrable (Function.uncurry fun ω H => hInner P yes (ω, H))
      (μ.prod (grassLaw n)) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact (measurable_hInner x0 P hP yes).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact abs_hInner_le x0 P hP yes _
  rw [integral_integral_swap hint]
  unfold promiseMean
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  simp only [hInner]
  have := sphereLaw_finite (n := n) (if yes then H else Hᗮ)
  have hint2 : Integrable (Function.uncurry fun ω x => sgnRun P (ω, x, H))
      (μ.prod (sphereLaw n (if yes then H else Hᗮ))) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact ((measurable_sgnRun P hP).comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact abs_sgnRun_le P _
  rw [integral_integral_swap hint2]
  rfl

lemma Psi_ge (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) (x : Sphere n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (hx : (x : Vec n) ∈ H) : 1 / 3 ≤ Psi μ P (x, H) := by
  set B := {ω | P.run ω x H = false}
  have hB : MeasurableSet B := (measurable_run P hP).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (x, H)))
    (measurableSet_singleton false)
  have hμB : μ B ≤ 1 / 3 := (hs x H hH).1 hx
  have heq : ∀ ω, sgnRun P (ω, x, H) = 1 - 2 * B.indicator 1 ω := by
    intro ω; unfold sgnRun; by_cases h : P.run ω x H <;> simp [B, h]; norm_num
  have h1 : Psi μ P (x, H) = 1 - 2 * μ.real B := by
    unfold Psi
    simp_rw [heq]
    rw [integral_sub, integral_const_mul, integral_indicator_one hB]
    · simp
    · exact integrable_const _
    · exact ((integrable_const (1:ℝ)).indicator hB).const_mul 2
  have h2 : μ.real B ≤ 1 / 3 := by
    have := ENNReal.toReal_mono (by norm_num) hμB
    rw [ENNReal.toReal_div] at this
    rw [measureReal_def]
    simpa using this
  rw [h1]; linarith

lemma Psi_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) (x : Sphere n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (hx : (x : Vec n) ∈ Hᗮ) : Psi μ P (x, H) ≤ -(1 / 3) := by
  set B := {ω | P.run ω x H = true}
  have hB : MeasurableSet B := (measurable_run P hP).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (x, H)))
    (measurableSet_singleton true)
  have hμB : μ B ≤ 1 / 3 := (hs x H hH).2 hx
  have heq : ∀ ω, sgnRun P (ω, x, H) = -1 + 2 * B.indicator 1 ω := by
    intro ω; unfold sgnRun; by_cases h : P.run ω x H <;> simp [B, h]; norm_num
  have h1 : Psi μ P (x, H) = -1 + 2 * μ.real B := by
    unfold Psi
    simp_rw [heq]
    rw [integral_add, integral_const_mul, integral_indicator_one hB]
    · simp
    · exact integrable_const _
    · exact ((integrable_const (1:ℝ)).indicator hB).const_mul 2
  have h2 : μ.real B ≤ 1 / 3 := by
    have := ENNReal.toReal_mono (by norm_num) hμB
    rw [ENNReal.toReal_div] at this
    rw [measureReal_def]
    simpa using this
  rw [h1]; linarith

lemma promiseMean_true_ge (x0 : Sphere n) (hn2 : 2 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) : 1 / 3 ≤ promiseMean n true (Psi μ P) := by
  have hT : Measurable (fun H => ∫ x, Psi μ P (x, H) ∂(sphereLaw n H)) :=
    measurable_sphereInt' x0 (fun H => H) measurable_starProj _ (measurable_Psi μ P hP)
  unfold promiseMean grassLaw
  simp only [if_true]
  change 1 / 3 ≤ ∫ H, ∫ x, Psi μ P (x, H) ∂sphereLaw n H ∂(Measure.map
    (fun G : Fin (n / 2) → Vec n => spanMap G) (Measure.pi fun _ => gaussVec n))
  have hsp := aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)
  rw [integral_map hsp hT.aestronglyMeasurable]
  have hint : Integrable (fun G : Fin (n / 2) → Vec n =>
      ∫ x, Psi μ P (x, spanMap G) ∂(sphereLaw n (spanMap G)))
      (Measure.pi fun _ : Fin (n / 2) => gaussVec n) := by
    refine Integrable.of_bound (hT.comp_aemeasurable hsp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sphereInt_le x0 _ _ ((measurable_Psi μ P hP).comp
      (measurable_id.prodMk measurable_const)) fun _ => abs_Psi_le μ P _
  have hae : ∀ᵐ G ∂(Measure.pi fun _ : Fin (n / 2) => gaussVec n),
      1 / 3 ≤ ∫ x, Psi μ P (x, spanMap G) ∂(sphereLaw n (spanMap G)) := by
    filter_upwards [ae_linearIndependent (n := n) (n / 2) (Nat.div_le_self _ _)] with G hG
    have hfr : Module.finrank ℝ (spanMap G) = n / 2 := by
      unfold spanMap; rw [finrank_span_eq_card hG, Fintype.card_fin]
    have hne : spanMap G ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hfr; omega
    exact sphereInt_ge x0 _ hne _ ((measurable_Psi μ P hP).comp
      (measurable_id.prodMk measurable_const)) (fun _ => abs_Psi_le μ P _) _
      fun x hx => Psi_ge μ P hP hs x _ hfr hx
  have := integral_mono_ae (integrable_const (1 / 3 : ℝ)) hint hae
  simpa using this

lemma promiseMean_false_le (x0 : Sphere n) (hn2 : 2 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) : promiseMean n false (Psi μ P) ≤ -(1 / 3) := by
  have hT : Measurable (fun H => ∫ x, Psi μ P (x, H) ∂(sphereLaw n Hᗮ)) :=
    measurable_sphereInt' x0 (fun H => Hᗮ) measurable_starProj_perp _ (measurable_Psi μ P hP)
  unfold promiseMean grassLaw
  simp only [Bool.false_eq_true, if_false]
  change ∫ H, ∫ x, Psi μ P (x, H) ∂sphereLaw n Hᗮ ∂(Measure.map
    (fun G : Fin (n / 2) → Vec n => spanMap G) (Measure.pi fun _ => gaussVec n)) ≤ -(1 / 3)
  have hsp := aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)
  rw [integral_map hsp hT.aestronglyMeasurable]
  have hint : Integrable (fun G : Fin (n / 2) → Vec n =>
      ∫ x, Psi μ P (x, spanMap G) ∂(sphereLaw n (spanMap G)ᗮ))
      (Measure.pi fun _ : Fin (n / 2) => gaussVec n) := by
    refine Integrable.of_bound (hT.comp_aemeasurable hsp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sphereInt_le x0 _ _ ((measurable_Psi μ P hP).comp
      (measurable_id.prodMk measurable_const)) fun _ => abs_Psi_le μ P _
  have hae : ∀ᵐ G ∂(Measure.pi fun _ : Fin (n / 2) => gaussVec n),
      ∫ x, Psi μ P (x, spanMap G) ∂(sphereLaw n (spanMap G)ᗮ) ≤ -(1 / 3) := by
    filter_upwards [ae_linearIndependent (n := n) (n / 2) (Nat.div_le_self _ _)] with G hG
    have hfr : Module.finrank ℝ (spanMap G) = n / 2 := by
      unfold spanMap; rw [finrank_span_eq_card hG, Fintype.card_fin]
    have hne : (spanMap G)ᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro h; rw [h, finrank_top, finrank_vec] at hfr; omega
    have := sphereInt_ge x0 _ hne (fun x => -Psi μ P (x, spanMap G))
      ((measurable_Psi μ P hP).comp (measurable_id.prodMk measurable_const)).neg
      (fun _ => by rw [abs_neg]; exact abs_Psi_le μ P _) (1 / 3)
      fun x hx => by have := Psi_le μ P hP hs x _ hfr hx; linarith
    rw [integral_neg] at this
    linarith
  have := integral_mono_ae hint (integrable_const (-(1 / 3) : ℝ)) hae
  simpa using this

end main

end VSPSqrt.Thm11Aux.PartM

namespace VSPSqrt.Thm11Aux

open PartM in
theorem exists_good_coin (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) (hP : P.IsMeasurable)
    (hs : SolvesVSP μ P) :
    ∃ ω, 1 / 6 ≤ adv n (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1) := by
  have x0 : Sphere n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hadv : (fun ω => adv n (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1)) =
      fun ω => (pmω P true ω - pmω P false ω) / 4 := rfl
  have hint : Integrable (fun ω => adv n (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1)) μ := by
    rw [hadv]
    exact ((integrable_pmω x0 μ P hP true).sub (integrable_pmω x0 μ P hP false)).div_const 4
  have hval : 1 / 6 ≤ ∫ ω, adv n (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1) ∂μ := by
    rw [hadv, integral_div, integral_sub (integrable_pmω x0 μ P hP true)
      (integrable_pmω x0 μ P hP false), integral_pmω x0 μ P hP true,
      integral_pmω x0 μ P hP false]
    have h1 := promiseMean_true_ge x0 h2 μ P hP hs
    have h3 := promiseMean_false_le x0 h2 μ P hP hs
    linarith
  obtain ⟨ω, hω⟩ := exists_integral_le hint
  exact ⟨ω, hval.trans hω⟩

end VSPSqrt.Thm11Aux

namespace VSPSqrt.Thm11Aux
lemma lower_main : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, ∀ n : ℕ, Even n → 2 ≤ n → N0 ≤ n →
    ∀ c ∈ costSet n, c0 * Real.sqrt n < (c : ℝ) + 1 := by
  obtain ⟨c0, hc0, N0, hA⟩ := adv_small
  refine ⟨c0, hc0, N0, fun n hn h2 hN c hc => ?_⟩
  obtain ⟨Ω, _, μ, hμ, P, hP, hcost, hs⟩ := hc
  by_contra hcon
  push Not at hcon
  obtain ⟨ω, hω⟩ := exists_good_coin n hn h2 μ P hP hs
  obtain ⟨D, hDm, hDc, hDo, hDr⟩ := derand P hP ω
  have h := hA n hn hN (c + 1) (by omega) (by push_cast; linarith) D hDm (by omega) hDo
  have hfun : (fun q : Sphere n × Submodule ℝ (Vec n) =>
      if D.run () q.1 q.2 then (1 : ℝ) else -1) =
      (fun q => if P.run ω q.1 q.2 then (1 : ℝ) else -1) := by
    funext q; rw [hDr]
  rw [hfun] at h
  linarith

lemma R13_mem (n : ℕ) (hn : 1 ≤ n) : R13 n ∈ costSet n := Nat.sInf_mem (costSet_nonempty n hn)

end VSPSqrt.Thm11Aux

open VSPSqrt in
theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, Even n → 2 ≤ n →
      c * Real.sqrt n ≤ (R13 n : ℝ) ∧ (R13 n : ℝ) ≤ C * Real.sqrt n := by
  obtain ⟨c0, hc0, N0, hL⟩ := Thm11Aux.lower_main
  obtain ⟨C, hC, hU⟩ := raz_upper_bound
  set M : ℕ := ⌈(2 / c0) ^ 2⌉₊ with hM
  set N1 : ℕ := max (max N0 M) 1 with hN1
  have hN1pos : (0 : ℝ) < N1 := by
    have : 1 ≤ N1 := le_max_right _ _
    exact_mod_cast this
  refine ⟨min (c0 / 2) (1 / Real.sqrt N1), C, lt_min (by positivity) (by positivity), hC,
    fun n hn h2 => ⟨?_, hU n hn h2⟩⟩
  have hmem := Thm11Aux.R13_mem n (by omega)
  obtain ⟨Ω, _, μ, hμ, P, hP, hcost, hs⟩ := hmem
  have h1 : (1 : ℝ) ≤ R13 n := by
    have := Thm11Aux.one_le_cost n hn h2 μ P hP hs
    exact_mod_cast this.trans hcost
  have hmem' := Thm11Aux.R13_mem n (by omega)
  by_cases hn1 : N1 ≤ n
  · have hL' := hL n hn h2 ((le_max_left _ _).trans ((le_max_left _ _).trans hn1)) _ hmem'
    have hMn : M ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn1)
    have hsq : 2 / c0 ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      calc (2 / c0) ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast hMn
    have h2c : 2 ≤ c0 * Real.sqrt n := by
      rw [div_le_iff₀ hc0] at hsq; linarith
    calc min (c0 / 2) (1 / Real.sqrt N1) * Real.sqrt n ≤ c0 / 2 * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ R13 n := by linarith
  · push Not at hn1
    have hs : Real.sqrt n ≤ Real.sqrt N1 := Real.sqrt_le_sqrt (by exact_mod_cast hn1.le)
    have hsN : 0 < Real.sqrt N1 := Real.sqrt_pos.mpr hN1pos
    calc min (c0 / 2) (1 / Real.sqrt N1) * Real.sqrt n ≤ 1 / Real.sqrt N1 * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ 1 / Real.sqrt N1 * Real.sqrt N1 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := by field_simp
      _ ≤ R13 n := h1
