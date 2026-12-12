-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P09.corollary_3_17
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:35:49.442892+00:00
-- url     : https://prove2.me/submissions/5ba7fe6d-64a5-4221-a634-caf0283d017f

import Definitions.hex_93.hex_97.Def_QAlgorithms_Papers_Independent_Intakenext100_P09
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Continuous and locally continuous homogeneous cohomology

The mixed cochains have a horizontal block and a vertical block on which continuity
is required near the diagonal. A locally finite prism built from a contraction
of the vertex space gives column exactness modulo globally continuous cochains.
A finite staircase with the augmented row contraction gives the comparison on
cohomology for the left translation action.
-/

open QAlgorithms.Papers.Independent.Intakenext100.P09
open CategoryTheory Opposite Simplicial AlgebraicTopology
open Set Filter unitInterval
open scoped BigOperators Topology

noncomputable section

universe u v w

namespace P09Comparison

/-! ## Alternating-face algebra -/

private abbrev precomp {A B : Type u} {V : Type v} [AddCommGroup V] (f : A → B) :
    AddCommGrpCat.of (B → V) ⟶ AddCommGrpCat.of (A → V) :=
  AddCommGrpCat.ofHom { toFun g := g ∘ f, map_zero' := rfl, map_add' _ _ := rfl }

private abbrev tupleCochains (X : Type u) (V : Type v) [AddCommGroup V] :
    SimplicialObject AddCommGrpCat.{max u v}ᵒᵖ where
  obj n := op (AddCommGrpCat.of (Cochain X V n.unop.len))
  map {n _m} f := (precomp (V := V) (fun (x : Fin (n.unop.len + 1) → X) i =>
    x (f.unop.toOrderHom i))).op
  map_id _ := rfl
  map_comp _ _ := rfl

private def tupleMap {X : Type u} {V : Type v} [AddCommGroup V] (f : X → X) :
    tupleCochains X V ⟶ tupleCochains X V where
  app n := (precomp (V := V) (fun (x : Fin (n.unop.len + 1) → X) i => f (x i))).op
  naturality _ _ _ := rfl

private def prismTuple {X : Type u} {n : ℕ} (a b : X → X) (i : Fin (n + 1))
    (x : Fin (n + 1) → X) (j : Fin (n + 2)) : X :=
  if j.val ≤ i.val then a (x (i.predAbove j)) else b (x (i.predAbove j))

private theorem succAboveVal {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

private theorem predAboveVal {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (i.predAbove j).val = if i.val < j.val then j.val - 1 else j.val := by
  simp [Fin.predAbove, Fin.lt_def, apply_dite Fin.val]

/-- The elementary prism between two maps of the vertex set. -/
private def prismHomotopy {X : Type u} {V : Type v} [AddCommGroup V] (a b : X → X) :
    CategoryTheory.SimplicialObject.Homotopy (tupleMap (V := V) a) (tupleMap b) where
  h i := (precomp (V := V) (prismTuple a b i)).op
  h_zero_comp_δ_zero n := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun j => prismTuple a b 0 x ((0 : Fin (n + 2)).succAbove j)) = f (fun j => b (x j))
    rfl
  h_last_comp_δ_last n := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun j => prismTuple a b (Fin.last n) x ((Fin.last (n + 1)).succAbove j)) =
      f (fun j => a (x j))
    congr 1
    funext j
    unfold prismTuple
    have hj := succAboveVal (Fin.last (n + 1)) j
    rw [if_pos (by simp; omega)] at hj
    rw [if_pos (by simp; omega)]
    congr 2
    apply Fin.ext
    rw [predAboveVal, hj, if_neg (by simp; omega)]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun k => prismTuple a b j.succ x (i.castSucc.succAbove k)) =
      f (prismTuple a b j (fun k => x (i.succAbove k)))
    congr 1
    funext k
    have hij' : i.val ≤ j.val := hij
    unfold prismTuple
    simp only [succAboveVal, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | (congr 2; apply Fin.ext; simp only [predAboveVal, succAboveVal,
      Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
  h_succ_comp_δ_castSucc_succ j := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun k => prismTuple a b j.succ x (j.castSucc.succ.succAbove k)) =
      f (fun k => prismTuple a b j.castSucc x (j.castSucc.succ.succAbove k))
    congr 1
    funext k
    unfold prismTuple
    simp only [succAboveVal, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | (congr 2; apply Fin.ext; simp only [predAboveVal, succAboveVal,
      Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun k => prismTuple a b j.castSucc x (i.succ.succAbove k)) =
      f (prismTuple a b j (fun k => x (i.succAbove k)))
    congr 1
    funext k
    have hji' : j.val < i.val := hji
    unfold prismTuple
    simp only [succAboveVal, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | (congr 2; apply Fin.ext; simp only [predAboveVal, succAboveVal,
      Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
  h_comp_σ_castSucc_of_le i j hij := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun k => prismTuple a b j x (i.castSucc.predAbove k)) =
      f (prismTuple a b j.succ (fun k => x (i.predAbove k)))
    congr 1
    funext k
    have hij' : i.val ≤ j.val := hij
    unfold prismTuple
    simp only [predAboveVal, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | (congr 2; apply Fin.ext; simp only [predAboveVal,
      Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
  h_comp_σ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro f
    funext x
    change f (fun k => prismTuple a b j x (i.succ.predAbove k)) =
      f (prismTuple a b j.castSucc (fun k => x (i.predAbove k)))
    congr 1
    funext k
    have hji' : j.val ≤ i.val := hji
    unfold prismTuple
    simp only [predAboveVal, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | (congr 2; apply Fin.ext; simp only [predAboveVal,
      Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)

private def prism {X : Type u} {V : Type v} [AddCommGroup V] (a b : X → X)
    (n : ℕ) (f : Cochain X V (n + 1)) : Cochain X V n :=
  fun x => ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • f (prismTuple a b i x)

private theorem tupleD_apply {X : Type u} {V : Type v} [AddCommGroup V] (n : ℕ)
    (f : Cochain X V n) :
    ((AlternatingFaceMapComplex.obj (tupleCochains X V)).d (n + 1) n).unop f =
      differential n f := by
  funext x
  rw [AlternatingFaceMapComplex.obj_d_eq, CategoryTheory.unop_sum]
  change AddCommGrpCat.homAddEquiv (∑ i : Fin (n + 2), ((-1 : ℤ)^i.val) • ((tupleCochains X V).δ i).unop) f x = _
  rw [map_sum]
  change ((∑ i : Fin (n + 2), ((-1 : ℤ)^i.val) •
    (AddCommGrpCat.homAddEquiv ((tupleCochains X V).δ i).unop :
      Cochain X V n →+ Cochain X V (n + 1))) f) x = _
  simp only [AddMonoidHom.finsetSum_apply, Finset.sum_apply,
    AddMonoidHom.zsmul_apply, Pi.smul_apply]
  rfl

private theorem differential_sq {X : Type u} {V : Type v} [AddCommGroup V]
    (n : ℕ) (f : Cochain X V n) : differential (n + 1) (differential n f) = 0 := by
  have h := (AlternatingFaceMapComplex.obj (tupleCochains X V)).d_comp_d (n + 2) (n + 1) n
  have hh := congrArg (fun k => k.unop f) h
  change _ = (0 : Cochain X V (n + 2)) at hh
  let D := AlternatingFaceMapComplex.obj (tupleCochains X V)
  change (D.d (n + 2) (n + 1)).unop ((D.d (n + 1) n).unop f) = 0 at hh
  dsimp only [D] at hh
  rw [tupleD_apply, tupleD_apply] at hh
  exact hh

private theorem prism_identity {X : Type u} {V : Type v} [AddCommGroup V] (a b : X → X)
    (n : ℕ) (f : Cochain X V (n + 1)) (x : Fin (n + 2) → X) :
    differential n (prism a b n f) x + prism a b (n + 1) (differential (n + 1) f) x =
      f (fun i => b (x i)) - f (fun i => a (x i)) := by
  let H := prismHomotopy (V := V) a b
  have h := H.toChainHomotopy.comm (n + 1)
  rw [dNext_eq _ (i' := n) (by simp), prevD_eq _ (j' := n + 2) (by simp)] at h
  have he := congrArg (fun k => k.unop f x) h
  have hH (k : ℕ) (g : Cochain X V (k + 1)) :
      (H.toChainHomotopy.hom k (k + 1)).unop g = -prism a b k g := by
    funext z
    change (CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom H k (k + 1)).unop g z = _
    rw [CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp only [CategoryTheory.unop_neg, CategoryTheory.unop_sum, CategoryTheory.unop_zsmul]
    change - (AddCommGrpCat.homAddEquiv (∑ i : Fin (k + 1), ((-1 : ℤ)^i.val) • (H.h i).unop) g z) = _
    rw [map_sum]
    change -(((∑ i : Fin (k + 1), ((-1 : ℤ)^i.val) •
      (AddCommGrpCat.homAddEquiv (H.h i).unop : Cochain X V (k + 1) →+ Cochain X V k)) g) z) = _
    simp only [AddMonoidHom.finsetSum_apply, Finset.sum_apply,
      AddMonoidHom.zsmul_apply, Pi.smul_apply]
    rfl
  let D := AlternatingFaceMapComplex.obj (tupleCochains X V)
  change f (fun i => a (x i)) =
    (D.d (n + 1) n).unop ((H.toChainHomotopy.hom n (n + 1)).unop f) x +
    (H.toChainHomotopy.hom (n + 1) (n + 2)).unop ((D.d (n + 2) (n + 1)).unop f) x +
    f (fun i => b (x i)) at he
  dsimp only [D] at he
  rw [hH, tupleD_apply, tupleD_apply, hH] at he
  simp only [map_neg, Pi.neg_apply] at he
  rw [he]
  abel

/-! ## Continuous time subdivision for the prism -/

/-- A compact family of real-valued continuous functions has a continuous minimum. -/
private theorem exists_continuous_minimum {P K : Type*} [TopologicalSpace P]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] {f : P × K → ℝ}
    (hf : Continuous f) : ∃ m : P → ℝ, Continuous m ∧
      (∀ p k, m p ≤ f (p, k)) ∧ (∀ p, ∃ k, m p = f (p, k)) := by
  classical
  have hmin (p : P) : ∃ k : K, ∀ l, f (p, k) ≤ f (p, l) := by
    obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := K))
      (f := fun k => f (p, k)) (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨k, fun l => hk (mem_univ l)⟩
  choose k hk using hmin
  let m (p : P) := f (p, k p)
  refine ⟨m, continuous_iff_continuousAt.mpr (fun p => ?_), hk, fun p => ⟨k p, rfl⟩⟩
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    let C : Set (P × K) := {z | f z ≤ a}
    have hC : IsClosed C := isClosed_le hf continuous_const
    have hopen : IsOpen ((Prod.fst '' C)ᶜ) := (isClosedMap_fst_of_compactSpace C hC).isOpen_compl
    have hp : p ∈ (Prod.fst '' C)ᶜ := by
      rintro ⟨⟨q, l⟩, hl, heq⟩
      change q = p at heq
      subst q
      exact (not_le_of_gt ha) ((hk p l).trans hl)
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact lt_of_not_ge (fun h => hq ⟨(q, k q), h, rfl⟩)
  · intro a ha
    have h : Continuous (fun q : P => f (q, k p)) := hf.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(isOpen_lt h continuous_const).mem_nhds ha] with q hq
    exact (hk q (k p)).trans_lt hq

private def dyadic (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

private theorem dyadic_pos (m : ℕ) : 0 < dyadic m := by unfold dyadic; positivity

set_option maxHeartbeats 900000 in
private theorem exists_continuous_step {P : Type*} [TopologicalSpace P] {k : ℕ}
    {f : P × (Fin (k + 1) → I) → ℝ} (hf : Continuous f)
    (hdiag : ∀ p t, 0 < f (p, fun _ => t)) :
    ∃ δ : P → ℝ, Continuous δ ∧ (∀ p, 0 < δ p) ∧
      ∀ p t, (∀ i j, dist (t i) (t j) ≤ δ p) → 0 < f (p, t) := by
  classical
  let K (m : ℕ) : Set (Fin (k + 1) → I) := {t | ∀ i j, dist (t i) (t j) ≤ dyadic m}
  have hcK (m : ℕ) : IsClosed (K m) := by
    have h : K m = ⋂ i, ⋂ j, {t | dist (t i) (t j) ≤ dyadic m} := by ext t; simp [K]
    rw [h]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hKne (m : ℕ) : (K m).Nonempty := ⟨fun _ => 0, fun i j => by
    simpa only [dist_self] using (dyadic_pos m).le⟩
  have hfun (m : ℕ) : ∃ g : P → ℝ, Continuous g ∧
      (∀ p t, t ∈ K m → g p ≤ f (p, t)) ∧ (∀ p, ∃ t ∈ K m, g p = f (p, t)) := by
    let : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hcK m).isCompact
    let : Nonempty (K m) := (hKne m).to_subtype
    obtain ⟨g, hg, hle, hget⟩ := exists_continuous_minimum
      (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) :
        Continuous (fun z : P × K m => f (z.1, z.2.val)))
    exact ⟨g, hg, fun p t ht => hle p ⟨t, ht⟩, fun p => by
      obtain ⟨t, ht⟩ := hget p
      exact ⟨t, t.property, ht⟩⟩
  choose g hg hle hget using hfun
  have hex (p : P) : ∃ m, 0 < g m p := by
    let c (t : I) := f (p, fun _ => t)
    have hc : Continuous c := hf.comp (continuous_const.prodMk (continuous_pi fun _ => continuous_id))
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I)) hc.continuousOn
    have htpos : 0 < c t := hdiag p t
    have hu : UniformContinuous (fun s : Fin (k + 1) → I => f (p, s)) :=
      CompactSpace.uniformContinuous_of_continuous (hf.comp (continuous_const.prodMk continuous_id))
    obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp hu (c t) htpos
    obtain ⟨m, hm⟩ : ∃ m, dyadic m < ε :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).eventually (gt_mem_nhds hε)).exists
    refine ⟨m, ?_⟩
    obtain ⟨s, hs, hgs⟩ := hget m p
    rw [hgs]
    have hd : dist s (fun _ => s 0) < ε :=
      (dist_pi_lt_iff hε).mpr fun i => (hs i 0).trans_lt hm
    have hd' := hclose hd
    rw [Real.dist_eq, abs_lt] at hd'
    have hm' : c t ≤ f (p, fun _ => s 0) := ht (mem_univ (s 0))
    linarith [hd'.1]
  let term (m : ℕ) (p : P) := dyadic (m + 1) * max 0 (min 1 (g m p))
  have hnonneg (m : ℕ) (p : P) : 0 ≤ term m p := mul_nonneg (dyadic_pos _).le (le_max_left _ _)
  have hbound (m : ℕ) (p : P) : term m p ≤ dyadic (m + 1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (max_le (by norm_num) (min_le_left 1 (g m p))) (dyadic_pos (m + 1)).le
  have hsum : Summable (fun m => dyadic (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hs (p : P) : Summable (fun m => term m p) :=
    Summable.of_nonneg_of_le (fun m => hnonneg m p) (fun m => hbound m p) hsum
  let δ (p : P) := ∑' m, term m p
  refine ⟨δ, continuous_tsum (fun m => continuous_const.mul
    (continuous_const.max (continuous_const.min (hg m)))) hsum (fun m p => ?_), ?_, ?_⟩
  · rw [Real.norm_of_nonneg (hnonneg m p)]
    exact hbound m p
  · intro p
    obtain ⟨m, hm⟩ := hex p
    exact (mul_pos (dyadic_pos _) (lt_max_of_lt_right (lt_min (by norm_num) hm))).trans_le
      ((hs p).le_tsum m (fun j _ => hnonneg j p))
  · intro p t ht
    let m := Nat.find (hex p)
    have hm : 0 < g m p := Nat.find_spec (hex p)
    have hleδ : δ p ≤ dyadic m := by
      have hz : ∑ i ∈ Finset.range m, term i p = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : g j p ≤ 0 := le_of_not_gt (Nat.find_min (hex p) (Finset.mem_range.mp hj))
        change dyadic (j + 1) * max 0 (min 1 (g j p)) = 0
        rw [max_eq_left (le_trans (min_le_right 1 (g j p)) hj'), mul_zero]
      have htail := (hs p).sum_add_tsum_nat_add m
      rw [hz, zero_add] at htail
      have hs₁ : Summable (fun i => term (i + m) p) := (summable_nat_add_iff m).mpr (hs p)
      have hs₂ : Summable (fun i => dyadic (i + m + 1)) := (summable_nat_add_iff m).mpr hsum
      change (∑' i, term (i + m) p) = δ p at htail
      rw [← htail]
      refine (hs₁.tsum_le_tsum (fun j => hbound _ _) hs₂).trans_eq ?_
      have heq (j : ℕ) : dyadic (j + m + 1) = dyadic m * dyadic j * (1 / 2 : ℝ) := by
        simp only [dyadic, pow_add, pow_one]
        ring
      simp_rw [heq, tsum_mul_right, tsum_mul_left]
      rw [show (∑' j, dyadic j) = 2 from tsum_geometric_two]
      ring
    exact hm.trans_le (hle m p t (fun i j => (ht i j).trans hleδ))

private def diagTuple {X : Type u} (k : ℕ) (y : X) : Fin (k + 1) → X := fun _ => y

/-- The continuity domain contains an open cozero neighborhood of the partial diagonal. -/
private def NearDiag {P X V : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace V]
    {n : ℕ} (f : P × (Fin (n + 1) → X) → V) : Prop :=
  ∃ r : P × (Fin (n + 1) → X) → ℝ, Continuous r ∧
    (∀ p y, 0 < r (p, diagTuple n y)) ∧ ContinuousOn f {z | 0 < r z}

private def prismDiff {X V : Type*} [AddCommGroup V] (a b : X → X)
    (n : ℕ) (f : Cochain X V (n + 1)) : Cochain X V n :=
  prism a b n f - prism a a n f

private theorem prismDiff_identity {X V : Type*} [AddCommGroup V] (a b : X → X)
    (n : ℕ) (f : Cochain X V (n + 1)) (x : Fin (n + 2) → X) :
    differential n (prismDiff a b n f) x + prismDiff a b (n + 1) (differential (n + 1) f) x =
      f (fun i => b (x i)) - f (fun i => a (x i)) := by
  simp only [prismDiff, map_sub, Pi.sub_apply]
  have h := prism_identity a a n f x
  rw [sub_self] at h
  calc
    _ = (differential n (prism a b n f) x + prism a b (n + 1) (differential (n + 1) f) x) -
        (differential n (prism a a n f) x + prism a a (n + 1) (differential (n + 1) f) x) := by abel
    _ = _ := by rw [prism_identity, h, sub_zero]

private def timeAt {Q : Type*} (δ : Q → ℝ) (i : ℕ) (q : Q) : I :=
  projIcc 0 1 zero_le_one ((i : ℝ) * δ q)

private theorem continuous_timeAt {Q : Type*} [TopologicalSpace Q] {δ : Q → ℝ}
    (hδ : Continuous δ) (i : ℕ) : Continuous (timeAt δ i) :=
  continuous_projIcc.comp (continuous_const.mul hδ)

private theorem timeAt_zero {Q : Type*} (δ : Q → ℝ) (q : Q) : timeAt δ 0 q = 0 := by
  apply Subtype.ext
  simp [timeAt]

private theorem timeAt_one {Q : Type*} {δ : Q → ℝ} {i : ℕ} {q : Q}
    (h : 1 ≤ (i : ℝ) * δ q) : timeAt δ i q = 1 := by
  apply Subtype.ext
  simp [timeAt, coe_projIcc, min_eq_left h]

private theorem dist_timeAt {Q : Type*} {δ : Q → ℝ} (hδ : ∀ q, 0 < δ q)
    (i : ℕ) (q : Q) : dist (timeAt δ i q) (timeAt δ (i + 1) q) ≤ δ q := by
  apply (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul _ _ |>.trans
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [show (i : ℝ) * δ q - ((i : ℝ) * δ q + δ q) = -δ q by ring, abs_neg,
    abs_of_pos (hδ q)]

private theorem eventually_timeAt_one {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {δ : P × X → ℝ} (hδ : Continuous δ) (hpos : ∀ q, 0 < δ q) {k : ℕ}
    (z : P × (Fin (k + 1) → X)) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ i ≥ N, ∀ j, timeAt δ i (w.1, w.2 j) = 1 := by
  classical
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  let r : ℝ := Finset.univ.inf' hne (fun j => δ (z.1, z.2 j))
  have hr : 0 < r := (Finset.lt_inf'_iff hne).mpr fun j _ => hpos _
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r / 2))
  have hh (j : Fin (k + 1)) : ∀ᶠ w : P × (Fin (k + 1) → X) in 𝓝 z, r / 2 < δ (w.1, w.2 j) := by
    have h : Continuous (fun w : P × (Fin (k + 1) → X) => δ (w.1, w.2 j)) :=
      hδ.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    have hh : r ≤ δ (z.1, z.2 j) := Finset.inf'_le _ (Finset.mem_univ j)
    exact (isOpen_lt continuous_const h).mem_nhds (show _ from (half_lt_self hr).trans_le hh)
  refine ⟨N, (eventually_all.mpr hh).mono (fun w hw i hi j => timeAt_one ?_)⟩
  have hNd : 1 < (N : ℝ) * (r / 2) := (div_lt_iff₀ (half_pos hr)).mp hN
  have hid : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  exact hNd.le.trans (mul_le_mul hid (hw j).le (half_pos hr).le (Nat.cast_nonneg i))

private theorem locallyFinite_support_of_eventual_zero {Q M : Type*} [TopologicalSpace Q] [Zero M]
    {f : ℕ → Q → M} (hf : ∀ q : Q, ∃ N : ℕ, ∀ᶠ w in 𝓝 q, ∀ j ≥ N, f j w = 0) :
    LocallyFinite (fun j => Function.support (f j)) := by
  intro q
  obtain ⟨N, hN⟩ := hf q
  refine ⟨{w | ∀ j ≥ N, f j w = 0}, hN, (Finset.range N).finite_toSet.subset ?_⟩
  rintro j ⟨w, hw, hw'⟩
  exact Finset.mem_range.mpr (lt_of_not_ge (fun hj => hw (hw' j hj)))

private theorem locallyFinite_mulSupport_of_eventual_one {Q : Type*} [TopologicalSpace Q]
    {f : ℕ → Q → ℝ} (hf : ∀ q : Q, ∃ N : ℕ, ∀ᶠ w in 𝓝 q, ∀ j ≥ N, f j w = 1) :
    LocallyFinite (fun j => Function.mulSupport (f j)) := by
  have hz (q : Q) : ∃ N : ℕ, ∀ᶠ w in 𝓝 q, ∀ j ≥ N, f j w - 1 = 0 := by
    obtain ⟨N, hN⟩ := hf q
    exact ⟨N, hN.mono fun w hw j hj => sub_eq_zero.mpr (hw j hj)⟩
  exact (locallyFinite_support_of_eventual_zero hz).subset (fun j w hw => sub_ne_zero.mpr hw)

private theorem continuousAt_local_sum {Q M : Type*} [TopologicalSpace Q] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] {f : ℕ → Q → M} {q : Q}
    (hN : ∃ N : ℕ, ∀ᶠ w in 𝓝 q, ∀ j ≥ N, f j w = 0)
    (hf : ∀ j, ContinuousAt (f j) q) : ContinuousAt (fun w => ∑ᶠ j, f j w) q := by
  obtain ⟨N, hN⟩ := hN
  have hcont : ContinuousAt (fun w => ∑ j ∈ Finset.range N, f j w) q :=
    tendsto_finsetSum (Finset.range N) (fun j _ => hf j)
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [hN] with w hw
  exact finsum_eq_sum_of_support_subset _ fun j hj => Finset.mem_range.mpr
    (lt_of_not_ge (fun h => hj (hw j h)))

private theorem nearDiag_global {P X V : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace V] {k : ℕ} {f : P × (Fin (k + 1) → X) → V} (hf : Continuous f) :
    NearDiag f := ⟨fun _ => 1, continuous_const, fun _ _ => zero_lt_one, hf.continuousOn⟩

private def vDiff {P X V : Type*} [AddCommGroup V] (n : ℕ)
    (f : P × (Fin (n + 1) → X) → V) : P × (Fin (n + 2) → X) → V :=
  fun z => differential n (fun y => f (z.1, y)) z.2

private def prismTerm {P X V : Type*} [AddCommGroup V] {n : ℕ}
    (A : ℕ → P → X → X) (f : P × (Fin (n + 2) → X) → V) (i : ℕ)
    (z : P × (Fin (n + 1) → X)) : V :=
  prismDiff (A i z.1) (A (i + 1) z.1) n (fun y => f (z.1, y)) z.2

private def prismSum {P X V : Type*} [AddCommGroup V] {n : ℕ}
    (A : ℕ → P → X → X) (f : P × (Fin (n + 2) → X) → V)
    (z : P × (Fin (n + 1) → X)) : V := ∑ᶠ i, prismTerm A f i z

private theorem continuous_prismTuple {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {a b : P → X → X} (ha : Continuous (fun z : P × X => a z.1 z.2))
    (hb : Continuous (fun z : P × X => b z.1 z.2)) {k : ℕ} (j : Fin (k + 1)) :
    Continuous (fun z : P × (Fin (k + 1) → X) => (z.1, prismTuple (a z.1) (b z.1) j z.2)) := by
  refine continuous_fst.prodMk (continuous_pi fun l => ?_)
  change Continuous (fun z : P × (Fin (k + 1) → X) => prismTuple (a z.1) (b z.1) j z.2 l)
  simp only [prismTuple]
  split_ifs
  · exact ha.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))
  · exact hb.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))

private theorem prismTerm_eq_zero {P X V : Type*} [AddCommGroup V] {n : ℕ}
    {A : ℕ → P → X → X} {f : P × (Fin (n + 2) → X) → V} {i : ℕ}
    {z : P × (Fin (n + 1) → X)} (h : ∀ j, A (i + 1) z.1 (z.2 j) = A i z.1 (z.2 j)) :
    prismTerm A f i z = 0 := by
  simp only [prismTerm, prismDiff, Pi.sub_apply, sub_eq_zero, prism]
  congr 1
  funext j
  apply congrArg (fun y => (((-1 : ℤ) ^ j.val) • f (z.1, y)))
  funext l
  simp [prismTuple, h]

private theorem continuousAt_prismTerm {P X V : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    {A : ℕ → P → X → X} (ha : ∀ i, Continuous (fun z : P × X => A i z.1 z.2))
    {n i : ℕ} {f : P × (Fin (n + 2) → X) → V} {z : P × (Fin (n + 1) → X)}
    (hf : ∀ j : Fin (n + 1), ContinuousAt f (z.1, prismTuple (A i z.1) (A (i + 1) z.1) j z.2))
    (hf' : ∀ j : Fin (n + 1), ContinuousAt f (z.1, prismTuple (A i z.1) (A i z.1) j z.2)) :
    ContinuousAt (prismTerm A f i) z := by
  unfold prismTerm prismDiff prism
  refine ContinuousAt.sub (tendsto_finsetSum _ fun j _ => ?_) (tendsto_finsetSum _ fun j _ => ?_)
  · change ContinuousAt (fun w => ((-1 : ℤ)^j.val) •
      f (w.1, prismTuple (A i w.1) (A (i + 1) w.1) j w.2)) z
    have hc : ContinuousAt (fun w => f (w.1, prismTuple (A i w.1) (A (i + 1) w.1) j w.2)) z := by
      exact (hf j).comp_of_eq (continuous_prismTuple (ha i) (ha (i + 1)) j).continuousAt rfl
    exact hc.const_smul ((-1 : ℤ)^j.val)
  · change ContinuousAt (fun w => ((-1 : ℤ)^j.val) •
      f (w.1, prismTuple (A i w.1) (A i w.1) j w.2)) z
    have hc : ContinuousAt (fun w => f (w.1, prismTuple (A i w.1) (A i w.1) j w.2)) z := by
      exact (hf' j).comp_of_eq (continuous_prismTuple (ha i) (ha i) j).continuousAt rfl
    exact hc.const_smul ((-1 : ℤ)^j.val)

private theorem prismSum_eq_range {P X V : Type*} [AddCommGroup V] {n : ℕ}
    {A : ℕ → P → X → X} {f : P × (Fin (n + 2) → X) → V} {p : P}
    {z : Fin (n + 1) → X} {N : ℕ} {c : X}
    (h : ∀ i ≥ N, ∀ j, A i p (z j) = c) :
    prismSum A f (p, z) = ∑ i ∈ Finset.range N, prismTerm A f i (p, z) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  exact lt_of_not_ge fun h' => hi (prismTerm_eq_zero fun j => by rw [h _ (by omega), h _ h'])

private theorem prismSum_identity {P X V : Type*} [AddCommGroup V] {n : ℕ}
    {A : ℕ → P → X → X} (hzero : ∀ p x, A 0 p x = x)
    {c : X} (hone : ∀ (z : P × (Fin (n + 2) → X)), ∃ N, ∀ i ≥ N, ∀ j, A i z.1 (z.2 j) = c)
    (f : P × (Fin (n + 2) → X) → V) (z : P × (Fin (n + 2) → X)) :
    vDiff n (prismSum A f) z + prismSum A (vDiff (n + 1) f) z = f (z.1, diagTuple (n + 1) c) - f z := by
  obtain ⟨N, hN⟩ := hone z
  have hd : vDiff n (prismSum A f) z =
      ∑ i ∈ Finset.range N, vDiff n (prismTerm A f i) z := by
    change differential n (fun y => prismSum A f (z.1, y)) z.2 = _
    simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    conv_lhs =>
      enter [2, j, 2]
      rw [prismSum_eq_range (z := deleteCoordinate j z.2) (c := c)
        (fun i hi l => hN i hi (j.succAbove l))]
    simp_rw [Finset.smul_sum]
    exact Finset.sum_comm
  rw [hd, prismSum_eq_range hN, ← Finset.sum_add_distrib]
  have hk (i : ℕ) : vDiff n (prismTerm A f i) z + prismTerm A (vDiff (n + 1) f) i z =
      f (z.1, fun j => A (i + 1) z.1 (z.2 j)) - f (z.1, fun j => A i z.1 (z.2 j)) :=
    prismDiff_identity (A i z.1) (A (i + 1) z.1) n (fun y => f (z.1, y)) z.2
  simp only [hk]
  rw [Finset.sum_range_sub (fun i => f (z.1, fun j => A i z.1 (z.2 j)))]
  simp only [hzero, hN N le_rfl]
  rfl

set_option maxHeartbeats 1000000 in
/-- The continuous subdivision of a contraction provides a primitive modulo global continuity. -/
private theorem nearDiag_exact {P X V : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [ContractibleSpace X] [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    {n : ℕ} {f : P × (Fin (n + 2) → X) → V} (hf : NearDiag f)
    (hd : Continuous (vDiff (n + 1) f)) :
    ∃ g : P × (Fin (n + 1) → X) → V, NearDiag g ∧ Continuous (f - vDiff n g) := by
  classical
  obtain ⟨r, hr, hrdiag, hfr⟩ := hf
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic X
  let E (z : (P × X) × (Fin (n + 2) → I)) := r (z.1.1, fun j => H (z.2 j, z.1.2))
  have hE : Continuous E := by
    apply hr.comp
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
    exact H.continuous.comp (((continuous_apply j).comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  obtain ⟨δ, hδ, hδpos, hδsmall⟩ := exists_continuous_step hE (fun q t => hrdiag q.1 (H (t, q.2)))
  let A (i : ℕ) (p : P) (y : X) := H (timeAt δ i (p, y), y)
  have hAc (i : ℕ) : Continuous (fun z : P × X => A i z.1 z.2) :=
    H.continuous.comp ((continuous_timeAt hδ i).prodMk continuous_snd)
  have hzero (p : P) (y : X) : A 0 p y = y := by simp [A, timeAt_zero, H.apply_zero]
  have htail {k : ℕ} (z : P × (Fin (k + 1) → X)) :
      ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ i ≥ N, ∀ j, A i w.1 (w.2 j) = c := by
    obtain ⟨N, hN⟩ := eventually_timeAt_one hδ hδpos z
    exact ⟨N, hN.mono (fun w hw i hi j => by dsimp only [A]; rw [hw i hi j, H.apply_one]; rfl)⟩
  have htermTail {k : ℕ} (F : P × (Fin (k + 2) → X) → V) (z : P × (Fin (k + 1) → X)) :
      ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ i ≥ N, prismTerm A F i w = 0 := by
    obtain ⟨N, hN⟩ := htail z
    exact ⟨N, hN.mono fun w hw i hi => prismTerm_eq_zero fun j =>
      (hw (i + 1) (by omega) j).trans (hw i hi j).symm⟩
  let R (p : P) := r (p, diagTuple (n + 1) c)
  have hR : Continuous R := hr.comp (continuous_id.prodMk continuous_const)
  have hRpos (p : P) : 0 < R p := hrdiag p c
  let D := P × (Fin (n + 1) → X)
  let r₁ (i : ℕ) (j : Fin (n + 1)) (z : D) := r (z.1, prismTuple (A i z.1) (A (i + 1) z.1) j z.2)
  let r₂ (i : ℕ) (j : Fin (n + 1)) (z : D) := r (z.1, prismTuple (A i z.1) (A i z.1) j z.2)
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  let rs (i : ℕ) (z : D) := Finset.univ.inf' hne (fun j => min (r₁ i j z) (r₂ i j z))
  let b (i : ℕ) (z : D) := max 0 (min 1 (rs i z / R z.1))
  have hb (i : ℕ) : Continuous (b i) := continuous_const.max (continuous_const.min
    ((Continuous.finset_inf'_apply hne fun j _ =>
      (hr.comp (continuous_prismTuple (hAc i) (hAc (i + 1)) j)).min
        (hr.comp (continuous_prismTuple (hAc i) (hAc i) j))).div
      (hR.comp continuous_fst) (fun z => (hRpos z.1).ne')))
  have hbNonneg (i : ℕ) (z : D) : 0 ≤ b i z := le_max_left _ _
  have hbTail (z : D) : ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ i ≥ N, b i w = 1 := by
    obtain ⟨N, hN⟩ := htail z
    refine ⟨N, hN.mono fun w hw i hi => ?_⟩
    have he (j : Fin (n + 1)) : r₁ i j w = R w.1 ∧ r₂ i j w = R w.1 := by
      have hnext := hw (i + 1) (show N ≤ i + 1 by omega)
      constructor
      · have heq : prismTuple (A i w.1) (A (i + 1) w.1) j w.2 = diagTuple (n + 1) c := by
          funext l
          simp [prismTuple, hw i hi, hnext, diagTuple]
        exact congrArg (fun y => r (w.1, y)) heq
      · have heq : prismTuple (A i w.1) (A i w.1) j w.2 = diagTuple (n + 1) c := by
          funext l
          simp [prismTuple, hw i hi, diagTuple]
        exact congrArg (fun y => r (w.1, y)) heq
    have heq : rs i w = R w.1 := by
      simp [rs, fun j => (he j).1, fun j => (he j).2]
    simp [b, heq, (hRpos w.1).ne']
  let B (z : D) := ∏ᶠ i, b i z
  have hB : Continuous B := continuous_finprod hb (locallyFinite_mulSupport_of_eventual_one hbTail)
  have hbDiag (p : P) (y : X) (i : ℕ) : 0 < b i (p, diagTuple n y) := by
    let t (j : Fin (n + 1)) (l : Fin (n + 2)) : I :=
      if l.val ≤ j.val then timeAt δ i (p, y) else timeAt δ (i + 1) (p, y)
    have h₁ (j : Fin (n + 1)) : 0 < r₁ i j (p, diagTuple n y) := by
      have hsmall (l l' : Fin (n + 2)) : dist (t j l) (t j l') ≤ δ (p, y) := by
        unfold t
        split_ifs
        · simpa using (hδpos (p, y)).le
        · exact dist_timeAt hδpos i _
        · rw [dist_comm]
          exact dist_timeAt hδpos i _
        · simpa using (hδpos (p, y)).le
      have h := hδsmall (p, y) (t j) hsmall
      convert h using 2
      apply congrArg (fun z => r (p, z))
      funext l
      simp [prismTuple, A, diagTuple, t, apply_ite (fun a => H (a, y))]
    have h₂ (j : Fin (n + 1)) : 0 < r₂ i j (p, diagTuple n y) := by
      have heq : prismTuple (A i p) (A i p) j (diagTuple n y) = diagTuple (n + 1) (A i p y) := by
        funext l
        simp [prismTuple, diagTuple]
      change 0 < r (p, _)
      rw [heq]
      exact hrdiag p (A i p y)
    have hrs : 0 < rs i (p, diagTuple n y) := (Finset.lt_inf'_iff hne).mpr fun j _ =>
      lt_min (h₁ j) (h₂ j)
    exact lt_max_of_lt_right (lt_min zero_lt_one (div_pos hrs (hRpos p)))
  have hBdiag (p : P) (y : X) : 0 < B (p, diagTuple n y) := by
    obtain ⟨N, hN⟩ := hbTail (p, diagTuple n y)
    dsimp only [B]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := Finset.range N) fun j hj =>
      Finset.mem_range.mpr (lt_of_not_ge fun h => hj (hN.self_of_nhds j h))]
    exact Finset.prod_pos (fun j _ => hbDiag p y j)
  have hprismNear : NearDiag (prismSum A f) := by
    refine ⟨B, hB, hBdiag, continuousOn_of_forall_continuousAt (fun z hz => ?_)⟩
    apply continuousAt_local_sum (htermTail f z)
    intro i
    have hbi : 0 < b i z := lt_of_le_of_ne (hbNonneg i z) (by
      intro heq
      obtain ⟨N, hN⟩ := hbTail z
      exact hz.ne' (finprod_eq_zero _ i heq.symm
        ((Finset.range N).finite_toSet.subset (fun j hj =>
          Finset.mem_range.mpr (lt_of_not_ge fun h => hj (hN.self_of_nhds j h))))))
    have hrs : 0 < rs i z := by
      have hf' : ¬ rs i z ≤ 0 := by
        intro hle
        have hle' := div_nonpos_of_nonpos_of_nonneg hle (hRpos z.1).le
        have hbz : b i z = 0 := max_eq_left ((min_le_right _ _).trans hle')
        exact hbi.ne' hbz
      exact lt_of_not_ge hf'
    have hh (j : Fin (n + 1)) := (Finset.lt_inf'_iff hne).mp hrs j (Finset.mem_univ j)
    exact continuousAt_prismTerm hAc
      (fun j => hfr.continuousAt ((isOpen_lt continuous_const hr).mem_nhds
        ((hh j).trans_le (min_le_left _ _))))
      (fun j => hfr.continuousAt ((isOpen_lt continuous_const hr).mem_nhds
        ((hh j).trans_le (min_le_right _ _))))
  have hprismD : Continuous (prismSum A (vDiff (n + 1) f)) :=
    continuous_iff_continuousAt.mpr (fun z => continuousAt_local_sum (htermTail _ z) fun _ =>
      continuousAt_prismTerm hAc (fun _ => hd.continuousAt) (fun _ => hd.continuousAt))
  refine ⟨-prismSum A f, ?_, ?_⟩
  · obtain ⟨s, hs, hsdiag, hsf⟩ := hprismNear
    exact ⟨s, hs, hsdiag, hsf.neg⟩
  · have hfConst : Continuous (fun z : P × (Fin (n + 2) → X) => f (z.1, diagTuple (n + 1) c)) := by
      refine hfr.comp_continuous (continuous_fst.prodMk continuous_const) ?_
      exact fun z => hrdiag z.1 c
    have heq : f - vDiff n (-prismSum A f) =
        (fun z : P × (Fin (n + 2) → X) => f (z.1, diagTuple (n + 1) c)) -
          prismSum A (vDiff (n + 1) f) := by
      funext z
      have h := prismSum_identity hzero (c := c) (fun w => by
        obtain ⟨N, hN⟩ := htail w
        exact ⟨N, hN.self_of_nhds⟩) f z
      have hh : vDiff n (-prismSum A f) z = -(vDiff n (prismSum A f) z) := by
        exact congrFun ((differential n).map_neg (fun y => prismSum A f (z.1, y))) z.2
      simp only [Pi.sub_apply, hh]
      rw [show f (z.1, diagTuple (n + 1) c) = vDiff n (prismSum A f) z +
        prismSum A (vDiff (n + 1) f) z + f z from (eq_sub_iff_add_eq.mp h).symm]
      abel
    rw [heq]
    exact hfConst.sub hprismD

/-! ## The equivariant bicomplex -/

private abbrev Mixed (G : Type u) (V : Type v) (p n : ℕ) :=
  ((Fin p → G) × (Fin (n + 1) → G)) → V

private def translateTuple {G : Type u} [Group G] {k : ℕ} (g : G) (x : Fin k → G) : Fin k → G :=
  fun j => g * x j

private def translatePair {G : Type u} [Group G] {p k : ℕ} (g : G)
    (z : (Fin p → G) × (Fin k → G)) : (Fin p → G) × (Fin k → G) :=
  (translateTuple g z.1, translateTuple g z.2)

private def IsEquivariant {G : Type u} {V : Type v} [Group G] [SMul G V] {p n : ℕ}
    (f : Mixed G V p n) : Prop := ∀ g z, f (translatePair g z) = g • f z

private def MixedLocal {G : Type u} {V : Type v} [Group G] [SMul G V] [TopologicalSpace G]
    [TopologicalSpace V] {p n : ℕ} (f : Mixed G V p n) : Prop := NearDiag f ∧ IsEquivariant f

private abbrev hDelete {G : Type u} {p : ℕ} (i : Fin (p + 1)) (x : Fin (p + 1) → G) : Fin p → G :=
  fun j => x (i.succAbove j)

private def hDiff {G : Type u} {V : Type v} [AddCommGroup V] (p : ℕ) {n : ℕ}
    (f : Mixed G V p n) : Mixed G V (p + 1) n :=
  fun z => ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • f (hDelete i z.1, z.2)

private def rowPush {G : Type u} {V : Type v} {p n : ℕ}
    (f : Mixed G V (p + 1) n) : Mixed G V p n :=
  fun z => f (Fin.cons (z.2 0) z.1, z.2)

section MixedCochains

variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem equiv_sub {p n : ℕ} {f g : Mixed G V p n} (hf : IsEquivariant f)
    (hg : IsEquivariant g) : IsEquivariant (f - g) := by
  intro k z
  change f (translatePair k z) - g (translatePair k z) = k • (f z - g z)
  rw [hf, hg, smul_sub]

private theorem local_sub {p n : ℕ} {f g : Mixed G V p n} (hf : MixedLocal f)
    (hg : MixedLocal g) : MixedLocal (f - g) := by
  obtain ⟨⟨r, hr, hrdiag, hrf⟩, hfe⟩ := hf
  obtain ⟨⟨s, hs, hsdiag, hsg⟩, hge⟩ := hg
  refine ⟨⟨fun z => min (r z) (s z), hr.min hs,
    fun x y => lt_min (hrdiag x y) (hsdiag x y), ?_⟩, equiv_sub hfe hge⟩
  refine (hrf.mono (t := {z | 0 < min (r z) (s z)}) (fun z hz => ?_)).sub (hsg.mono fun z hz => ?_)
  · exact (lt_min_iff.mp (show 0 < min (r z) (s z) from hz)).1
  · exact (lt_min_iff.mp (show 0 < min (r z) (s z) from hz)).2

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem equiv_hDiff {p n : ℕ} {f : Mixed G V p n} (hf : IsEquivariant f) :
    IsEquivariant (hDiff p f) := by
  intro g z
  simp only [hDiff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((-1 : ℤ) ^ i.val) • f (translatePair g (hDelete i z.1, z.2)) = _
  rw [hf, smul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem equiv_vDiff {p n : ℕ} {f : Mixed G V p n} (hf : IsEquivariant f) :
    IsEquivariant (vDiff n f) := by
  intro g z
  simp only [vDiff, differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((-1 : ℤ) ^ i.val) • f (translatePair g (z.1, deleteCoordinate i z.2)) = _
  rw [hf, smul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem translate_cons {p : ℕ} (g y : G) (x : Fin p → G) :
    Fin.cons (g * y) (translateTuple g x) = translateTuple g (Fin.cons y x) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [translateTuple]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem equiv_rowPush {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : IsEquivariant f) :
    IsEquivariant (rowPush f) := by
  intro g z
  change f (Fin.cons (g * z.2 0) (translateTuple g z.1), translateTuple g z.2) = _
  rw [translate_cons]
  exact hf g (Fin.cons (z.2 0) z.1, z.2)

end MixedCochains

section MixedTopology

variable {G : Type u} {V : Type v} [TopologicalSpace G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

private theorem continuous_hDelete {p : ℕ} (i : Fin (p + 1)) :
    Continuous (fun x : Fin (p + 1) → G => hDelete i x) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

private theorem continuous_deleteCoordinate {n : ℕ} (i : Fin (n + 2)) :
    Continuous (fun x : Fin (n + 2) → G => deleteCoordinate i x) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

private theorem continuous_rowInsert {p n : ℕ} :
    Continuous (fun z : (Fin p → G) × (Fin (n + 1) → G) =>
      (Fin.cons (α := fun _ => G) (z.2 0) z.1, z.2)) := by
  have hf : Continuous (fun z : (Fin p → G) × (Fin (n + 1) → G) => z.2 0) :=
    (continuous_apply (0 : Fin (n + 1))).comp continuous_snd
  exact (hf.finCons (A := fun _ : Fin (p + 1) => G) continuous_fst).prodMk continuous_snd

private theorem nearDiag_hDiff {p n : ℕ} {f : Mixed G V p n} (hf : NearDiag f) :
    NearDiag (hDiff p f) := by
  classical
  obtain ⟨r, hr, hrd, hrf⟩ := hf
  let R (i : Fin (p + 1)) (z : (Fin (p + 1) → G) × (Fin (n + 1) → G)) := (hDelete i z.1, z.2)
  have hR (i : Fin (p + 1)) : Continuous (R i) :=
    ((continuous_hDelete i).comp continuous_fst).prodMk continuous_snd
  have hne : (Finset.univ : Finset (Fin (p + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨fun z => Finset.univ.inf' hne (fun i => r (R i z)),
    Continuous.finset_inf'_apply hne (fun i _ => hr.comp (hR i)), ?_, ?_⟩
  · exact fun x y => (Finset.lt_inf'_iff hne).mpr fun i _ => hrd (hDelete i x) y
  · unfold hDiff
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hi : ContinuousOn (fun z => f (R i z)) {z | 0 < Finset.univ.inf' hne (fun j => r (R j z))} :=
      hrf.comp (hR i).continuousOn (fun z hz => by
        change 0 < r (R i z)
        exact (Finset.lt_inf'_iff hne).mp
          (show 0 < Finset.univ.inf' hne (fun j => r (R j z)) from hz) i (Finset.mem_univ i))
    exact hi.const_smul ((-1 : ℤ)^i.val)

private theorem nearDiag_vDiff {p n : ℕ} {f : Mixed G V p n} (hf : NearDiag f) :
    NearDiag (vDiff n f) := by
  classical
  obtain ⟨r, hr, hrd, hrf⟩ := hf
  let R (i : Fin (n + 2)) (z : (Fin p → G) × (Fin (n + 2) → G)) := (z.1, deleteCoordinate i z.2)
  have hR (i : Fin (n + 2)) : Continuous (R i) :=
    continuous_fst.prodMk ((continuous_deleteCoordinate i).comp continuous_snd)
  have hne : (Finset.univ : Finset (Fin (n + 2))).Nonempty := Finset.univ_nonempty
  refine ⟨fun z => Finset.univ.inf' hne (fun i => r (R i z)),
    Continuous.finset_inf'_apply hne (fun i _ => hr.comp (hR i)), ?_, ?_⟩
  · exact fun x y => (Finset.lt_inf'_iff hne).mpr fun _ _ => hrd x y
  · change ContinuousOn (fun z => ∑ i : Fin (n + 2), ((-1 : ℤ)^i.val) • f (R i z)) _
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hi : ContinuousOn (fun z => f (R i z)) {z | 0 < Finset.univ.inf' hne (fun j => r (R j z))} :=
      hrf.comp (hR i).continuousOn (fun z hz => by
        change 0 < r (R i z)
        exact (Finset.lt_inf'_iff hne).mp
          (show 0 < Finset.univ.inf' hne (fun j => r (R j z)) from hz) i (Finset.mem_univ i))
    exact hi.const_smul ((-1 : ℤ)^i.val)

omit [AddCommGroup V] [IsTopologicalAddGroup V] in
private theorem nearDiag_rowPush {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : NearDiag f) :
    NearDiag (rowPush f) := by
  obtain ⟨r, hr, hrd, hrf⟩ := hf
  refine ⟨_, hr.comp continuous_rowInsert, fun x y => hrd (Fin.cons y x) y, ?_⟩
  exact hrf.comp continuous_rowInsert.continuousOn (fun _ hz => hz)

private theorem continuous_hDiff {p n : ℕ} {f : Mixed G V p n} (hf : Continuous f) :
    Continuous (hDiff p f) := by
  unfold hDiff
  refine continuous_finsetSum _ fun i _ => ?_
  have hi : Continuous (fun z : (Fin (p + 1) → G) × (Fin (n + 1) → G) => f (hDelete i z.1, z.2)) :=
    hf.comp (((continuous_hDelete i).comp continuous_fst).prodMk continuous_snd)
  exact hi.const_smul ((-1 : ℤ)^i.val)

private theorem continuous_vDiff {p n : ℕ} {f : Mixed G V p n} (hf : Continuous f) :
    Continuous (vDiff n f) := by
  change Continuous (fun z : (Fin p → G) × (Fin (n + 2) → G) =>
    ∑ i : Fin (n + 2), ((-1 : ℤ)^i.val) • f (z.1, deleteCoordinate i z.2))
  refine continuous_finsetSum _ fun i _ => ?_
  have hi : Continuous (fun z : (Fin p → G) × (Fin (n + 2) → G) => f (z.1, deleteCoordinate i z.2)) :=
    hf.comp (continuous_fst.prodMk ((continuous_deleteCoordinate i).comp continuous_snd))
  exact hi.const_smul ((-1 : ℤ)^i.val)

omit [AddCommGroup V] [IsTopologicalAddGroup V] in
private theorem continuous_rowPush {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : Continuous f) :
    Continuous (rowPush f) := hf.comp continuous_rowInsert

omit [AddCommGroup V] [IsTopologicalAddGroup V] in
private theorem continuous_nearDiag_zero {p : ℕ} {f : Mixed G V p 0} (hf : NearDiag f) :
    Continuous f := by
  obtain ⟨r, _, hrd, hrf⟩ := hf
  rw [← continuousOn_univ]
  apply hrf.mono
  intro z _
  have hh : diagTuple 0 (z.2 0) = z.2 := by
    funext j
    have hj : j = 0 := by apply Fin.ext; simp
    rw [hj]
    rfl
  change 0 < r (z.1, z.2)
  rw [← hh]
  exact hrd z.1 (z.2 0)

end MixedTopology

private theorem hDiff_sub {G : Type u} {V : Type v} [AddCommGroup V] (p : ℕ) {n : ℕ}
    (f g : Mixed G V p n) : hDiff p (f - g) = hDiff p f - hDiff p g := by
  funext z
  simp [hDiff, smul_sub, Finset.sum_sub_distrib]

private theorem vDiff_sub {X : Type u} {P V : Type*} [AddCommGroup V] (n : ℕ)
    (f g : P × (Fin (n + 1) → X) → V) : vDiff n (f - g) = vDiff n f - vDiff n g := by
  funext z
  change differential n ((fun y => f (z.1, y)) - (fun y => g (z.1, y))) z.2 = _
  rw [map_sub]
  rfl

private theorem vDiff_sq {X P V : Type*} [AddCommGroup V] (n : ℕ)
    (f : P × (Fin (n + 1) → X) → V) : vDiff (n + 1) (vDiff n f) = 0 := by
  funext z
  exact congrFun (differential_sq n (fun y => f (z.1, y))) z.2

private theorem hDiff_sq {G : Type u} {V : Type v} [AddCommGroup V] (p n : ℕ)
    (f : Mixed G V (p + 1) n) : hDiff (p + 2) (hDiff (p + 1) f) = 0 := by
  funext z
  exact congrFun (differential_sq p (fun x => f (x, z.2))) z.1

private theorem hDiff_comm_vDiff {G : Type u} {V : Type v} [AddCommGroup V] (p n : ℕ)
    (f : Mixed G V p n) : hDiff p (vDiff n f) = vDiff n (hDiff p f) := by
  funext z
  simp only [hDiff, vDiff, differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

private theorem row_identity {G : Type u} {V : Type v} [AddCommGroup V] (p n : ℕ)
    (f : Mixed G V (p + 1) n) : rowPush (hDiff (p + 1) f) = f - hDiff p (rowPush f) := by
  funext z
  simp only [rowPush, hDiff, Pi.sub_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [show hDelete i.succ (Fin.cons (z.2 0) z.1) = Fin.cons (z.2 0) (hDelete i z.1)
      from Fin.cons_comp_succ_succAbove _ _ _]

private theorem hDiff_sq_zero {G : Type u} {V : Type v} [AddCommGroup V] (n : ℕ)
    (f : Mixed G V 0 n) : hDiff 1 (hDiff 0 f) = 0 := by
  funext z
  have h (x x' : Fin 0 → G) : f (x, z.2) = f (x', z.2) := by
    rw [show x = x' from Subsingleton.elim _ _]
  change (∑ i : Fin 2, ((-1 : ℤ)^i.val) • ∑ j : Fin 1, ((-1 : ℤ)^j.val) •
    f (hDelete j (hDelete i z.1), z.2)) = 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_smul]
  exact add_neg_eq_zero.mpr (h _ _)

private theorem hDiff_sq_all {G : Type u} {V : Type v} [AddCommGroup V] (p n : ℕ)
    (f : Mixed G V p n) : hDiff (p + 1) (hDiff p f) = 0 := by
  cases p with
  | zero => exact hDiff_sq_zero n f
  | succ p => exact hDiff_sq p n f

section EquivariantColumn

variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]

private def normalizePair {p n : ℕ} (z : (Fin (p + 1) → G) × (Fin (n + 1) → G)) :=
  translatePair (z.1 0)⁻¹ z

private theorem continuous_normalizePair {p n : ℕ} :
    Continuous (normalizePair (G := G) (p := p) (n := n)) := by
  have h : Continuous (fun z : (Fin (p + 1) → G) × (Fin (n + 1) → G) => (z.1 0)⁻¹) :=
    ((continuous_apply 0).comp continuous_fst).inv
  exact (continuous_pi fun i => h.mul ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun j => h.mul ((continuous_apply j).comp continuous_snd))

private def makeEquivariant {p n : ℕ} (f : Mixed G V (p + 1) n) : Mixed G V (p + 1) n :=
  fun z => (z.1 0) • f (normalizePair z)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem makeEquivariant_eq {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : IsEquivariant f) :
    makeEquivariant f = f := by
  funext z
  unfold makeEquivariant normalizePair
  rw [hf, smul_inv_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem makeEquivariant_isEquivariant {p n : ℕ} (f : Mixed G V (p + 1) n) :
    IsEquivariant (makeEquivariant f) := by
  intro g z
  have h : normalizePair (translatePair g z) = normalizePair z := by
    apply Prod.ext <;> funext j <;> simp [normalizePair, translatePair, translateTuple, mul_assoc]
  change (g * z.1 0) • f (normalizePair (translatePair g z)) = g • (z.1 0) • f (normalizePair z)
  rw [h, mul_smul]

private theorem makeEquivariant_nearDiag {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : NearDiag f) :
    MixedLocal (makeEquivariant f) := by
  obtain ⟨r, hr, hrd, hrf⟩ := hf
  refine ⟨⟨r ∘ normalizePair, hr.comp continuous_normalizePair, ?_, ?_⟩,
    makeEquivariant_isEquivariant f⟩
  · intro x y
    exact hrd (translateTuple (x 0)⁻¹ x) ((x 0)⁻¹ * y)
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn.smul
      (hrf.comp continuous_normalizePair.continuousOn (fun _ hz => hz))

omit [IsTopologicalAddGroup V] in
private theorem continuous_makeEquivariant {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : Continuous f) :
    Continuous (makeEquivariant f) :=
  ((continuous_apply 0).comp continuous_fst).smul (hf.comp continuous_normalizePair)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem makeEquivariant_sub {p n : ℕ} (f g : Mixed G V (p + 1) n) :
    makeEquivariant (f - g) = makeEquivariant f - makeEquivariant g := by
  funext z
  exact smul_sub _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem makeEquivariant_vDiff {p n : ℕ} (f : Mixed G V (p + 1) n) :
    makeEquivariant (vDiff n f) = vDiff n (makeEquivariant f) := by
  funext z
  simp only [vDiff, differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, makeEquivariant, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

private theorem equiv_column_exact [ContractibleSpace G] {p n : ℕ}
    {f : Mixed G V (p + 1) (n + 1)} (hf : MixedLocal f) (hv : Continuous (vDiff (n + 1) f)) :
    ∃ g : Mixed G V (p + 1) n, MixedLocal g ∧ Continuous (f - vDiff n g) := by
  obtain ⟨g, hg, hvg⟩ := nearDiag_exact hf.1 hv
  refine ⟨makeEquivariant g, makeEquivariant_nearDiag hg, ?_⟩
  have h := continuous_makeEquivariant hvg
  rwa [makeEquivariant_sub, makeEquivariant_eq hf.2, makeEquivariant_vDiff] at h

private theorem local_vDiff {p n : ℕ} {f : Mixed G V p n} (hf : MixedLocal f) :
    MixedLocal (vDiff n f) := ⟨nearDiag_vDiff hf.1, equiv_vDiff hf.2⟩

private theorem local_hDiff {p n : ℕ} {f : Mixed G V p n} (hf : MixedLocal f) :
    MixedLocal (hDiff p f) := ⟨nearDiag_hDiff hf.1, equiv_hDiff hf.2⟩

private theorem local_rowPush {p n : ℕ} {f : Mixed G V (p + 1) n} (hf : MixedLocal f) :
    MixedLocal (rowPush f) := ⟨nearDiag_rowPush hf.1, equiv_rowPush hf.2⟩

/-- Comparison by a finite staircase in the bicomplex modulo continuous cochains. -/
private theorem staircase [ContractibleSpace G] (n p : ℕ)
    (f : Mixed G V (p + 1) (n + 1)) (hf : MixedLocal f)
    (hv : Continuous (vDiff (n + 1) f)) (hh : Continuous (hDiff (p + 1) f)) :
    ∃ g : Mixed G V (p + 1) n, MixedLocal g ∧ Continuous (f - vDiff n g) ∧
      Continuous (hDiff (p + 1) g) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨g, hg, hvg⟩ := equiv_column_exact hf hv
    exact ⟨g, hg, hvg, continuous_hDiff (continuous_nearDiag_zero hg.1)⟩
  | succ n ih =>
    obtain ⟨g, hg, hvg⟩ := equiv_column_exact hf hv
    have hgv : Continuous (vDiff (n + 1) (hDiff (p + 1) g)) := by
      have h := continuous_hDiff hvg
      rw [hDiff_sub, hDiff_comm_vDiff] at h
      convert hh.sub h using 1 <;> abel
    obtain ⟨b, hb, hbv, hbh⟩ := ih (p + 1) (hDiff (p + 1) g) (local_hDiff hg) hgv
      (by rw [hDiff_sq]; exact continuous_const)
    refine ⟨g - vDiff n (rowPush b), local_sub hg (local_vDiff (local_rowPush hb)), ?_, ?_⟩
    · rw [vDiff_sub, vDiff_sq, sub_zero]
      exact hvg
    · rw [hDiff_sub, hDiff_comm_vDiff]
      have hconst := continuous_rowPush hbh
      rw [row_identity] at hconst
      have hdconst := continuous_vDiff hconst
      rw [vDiff_sub] at hdconst
      convert hbv.add hdconst using 1 <;> abel

private theorem mixed_smoothing [ContractibleSpace G] (n : ℕ)
    (f : Mixed G V 0 (n + 1)) (hf : MixedLocal f) (hv : Continuous (vDiff (n + 1) f)) :
    ∃ g : Mixed G V 0 n, MixedLocal g ∧ Continuous (f - vDiff n g) := by
  obtain ⟨g, hg, hvg, hhg⟩ := staircase n 0 (hDiff 0 f) (local_hDiff hf) (by
    rw [← hDiff_comm_vDiff]; exact continuous_hDiff hv) (by
    rw [hDiff_sq_zero]; exact continuous_const)
  let b : Mixed G V 0 n := rowPush g
  refine ⟨b, local_rowPush hg, ?_⟩
  have h2 := continuous_vDiff (continuous_rowPush hhg)
  rw [row_identity, vDiff_sub, ← hDiff_comm_vDiff] at h2
  have h3 : Continuous (hDiff 0 (f - vDiff n b)) := by
    dsimp only [b]
    rw [hDiff_sub]
    convert hvg.add h2 using 1 <;> abel
  have hrow : rowPush (hDiff 0 (f - vDiff n b)) = f - vDiff n b := by
    funext z
    have hh : hDelete (0 : Fin 1) (Fin.cons (z.2 0) z.1) = z.1 := Subsingleton.elim _ _
    simp [rowPush, hDiff, hh]
  simpa only [hrow] using continuous_rowPush h3

end EquivariantColumn

/-! ## Passage to the homogeneous group cochains -/

section GroupCochains

variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] [ContinuousSMul G V]

omit [Group G] [IsTopologicalGroup G] [DistribMulAction G V] [ContinuousSMul G V] in
private theorem mem_germ_iff_cover {n : ℕ} {f : Cochain G V n} :
    f ∈ germCochains n ↔ ∃ U : OpenCover G, ContinuousOn f (coverDiagonal U n) := by
  have : Nonempty (OpenCover G) := ⟨{
    sets := {univ}
    isOpen := by simp
    covers := fun x => ⟨univ, mem_singleton _, mem_univ x⟩ }⟩
  have hDirected : Directed (· ≤ ·) (fun U : OpenCover G => coverCochains (V := V) U n) := by
    intro U W
    let R : OpenCover G := {
      sets := {s | ∃ A ∈ U.sets, ∃ B ∈ W.sets, s = A ∩ B}
      isOpen := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact (U.isOpen A hA).inter (W.isOpen B hB)
      covers := by
        intro x
        obtain ⟨A, hA, hxA⟩ := U.covers x
        obtain ⟨B, hB, hxB⟩ := W.covers x
        exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩ }
    refine ⟨R, ?_, ?_⟩
    · intro a (ha : ContinuousOn a (coverDiagonal U n))
      refine ha.mono ?_
      rintro x ⟨_, ⟨A, hA, B, hB, rfl⟩, hx⟩
      exact ⟨A, hA, fun i => (hx i).1⟩
    · intro a (ha : ContinuousOn a (coverDiagonal W n))
      refine ha.mono ?_
      rintro x ⟨_, ⟨A, hA, B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, fun i => (hx i).2⟩
  exact AddSubgroup.mem_iSup_of_directed hDirected

private theorem germ_of_openNeighborhood {n : ℕ} {f : Cochain G V n}
    {N : Set (Fin (n + 1) → G)} (hN : IsOpen N) (hd : ∀ x, diagTuple n x ∈ N)
    (hf : ContinuousOn f N) : f ∈ germCochains n := by
  let U : OpenCover G := {
    sets := {W | IsOpen W ∧ univ.pi (fun _ : Fin (n + 1) => W) ⊆ N}
    isOpen := fun _ hW => hW.1
    covers := by
      intro x
      obtain ⟨B, hB, hBN⟩ := isOpen_pi_iff'.mp hN (diagTuple n x) (hd x)
      refine ⟨⋂ i, B i, ⟨isOpen_iInter_of_finite (fun i => (hB i).1), ?_⟩,
        mem_iInter.mpr (fun i => (hB i).2)⟩
      intro y hy
      apply hBN
      exact mem_pi.mpr fun i _ => mem_iInter.mp (mem_pi.mp hy i (mem_univ i)) i }
  refine mem_germ_iff_cover.mpr ⟨U, hf.mono ?_⟩
  rintro x ⟨W, hW, hx⟩
  exact hW.2 (mem_pi.mpr fun i _ => hx i)

private def liftCochain {n : ℕ} (f : Cochain G V n) : Mixed G V 0 n := fun z => f z.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul G V] in
private theorem equiv_lift {n : ℕ} {f : Cochain G V n} (hf : f ∈ equivariantCochains G n) :
    IsEquivariant (liftCochain f) := by
  intro g z
  exact hf g z.2

private theorem local_lift {n : ℕ} {f : Cochain G V n} (hf : f ∈ germEquivariant G n) :
    MixedLocal (liftCochain f) := by
  obtain ⟨U, hU⟩ := mem_germ_iff_cover.mp hf.1
  obtain ⟨W, hW, h1⟩ := U.covers 1
  let O : Set (Fin (n + 1) → G) := univ.pi (fun _ => W)
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => U.isOpen W hW
  have hO₁ : diagTuple n (1 : G) ∈ O := mem_pi.mpr fun _ _ => h1
  have hfo : ContinuousOn f O := hU.mono fun _ hz => ⟨W, hW, fun j => mem_pi.mp hz j (mem_univ j)⟩
  let : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  obtain ⟨r, hr, hrone, hrout⟩ := CompletelyRegularSpace.completely_regular_isOpen _ O hO hO₁
  let norm (y : Fin (n + 1) → G) := translateTuple (y 0)⁻¹ y
  have hnorm : Continuous norm := continuous_pi fun j =>
    ((continuous_apply 0).inv.mul (continuous_apply j))
  let R (z : (Fin 0 → G) × (Fin (n + 1) → G)) := 1 - (r (norm z.2) : ℝ)
  have hR : Continuous R := continuous_const.sub (continuous_subtype_val.comp (hr.comp
    (hnorm.comp continuous_snd)))
  refine ⟨⟨R, hR, ?_, ?_⟩, equiv_lift hf.2⟩
  · intro x y
    have hn : norm (diagTuple n y) = diagTuple n 1 := by
      funext j
      exact inv_mul_cancel y
    simp [R, hn, hrone]
  · have hf' : liftCochain f = fun z => z.2 0 • f (norm z.2) := by
      funext z
      change f z.2 = z.2 0 • f (fun j => (z.2 0)⁻¹ * z.2 j)
      have h : f (fun j => (z.2 0)⁻¹ * z.2 j) = (z.2 0)⁻¹ • f z.2 := hf.2 _ _
      rw [h, smul_inv_smul]
    rw [hf']
    apply ((continuous_apply 0).comp continuous_snd).continuousOn.smul
    refine hfo.comp (hnorm.comp continuous_snd).continuousOn (fun z hz => ?_)
    by_contra h
    have hr' := hrout h
    change 0 < 1 - (r (norm z.2) : ℝ) at hz
    rw [hr'] at hz
    norm_num at hz

private def restrictCochain {n : ℕ} (f : Mixed G V 0 n) : Cochain G V n :=
  fun z => f (Fin.elim0, z)

private theorem restrict_local {n : ℕ} {f : Mixed G V 0 n} (hf : MixedLocal f) :
    restrictCochain f ∈ germEquivariant G n := by
  obtain ⟨⟨r, hr, hrd, hrf⟩, hfe⟩ := hf
  let R (z : Fin (n + 1) → G) := r (Fin.elim0, z)
  have hR : Continuous R := hr.comp (continuous_const.prodMk continuous_id)
  refine ⟨germ_of_openNeighborhood (isOpen_lt continuous_const hR)
    (fun x => hrd _ x) (hrf.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => hz)), ?_⟩
  intro g z
  have h : translatePair g (Fin.elim0, z) = (Fin.elim0, fun i => g * z i) := by
    exact Prod.ext (Subsingleton.elim _ _) rfl
  change f (Fin.elim0, fun i => g * z i) = g • f (Fin.elim0, z)
  rw [← h]
  exact hfe g (Fin.elim0, z)

private theorem cochain_smoothing [ContractibleSpace G] (n : ℕ) (f : Cochain G V (n + 1))
    (hf : f ∈ germEquivariant G (n + 1)) (hd : Continuous (differential (n + 1) f)) :
    ∃ b : Cochain G V n, b ∈ germEquivariant G n ∧ Continuous (f - differential n b) := by
  obtain ⟨g, hg, hvg⟩ := mixed_smoothing n (liftCochain f) (local_lift hf) (hd.comp continuous_snd)
  exact ⟨restrictCochain g, restrict_local hg, hvg.comp (continuous_const.prodMk continuous_id)⟩

private theorem cochain_zero_continuous (f : Cochain G V 0) (hf : f ∈ germEquivariant G 0) :
    Continuous f := (continuous_nearDiag_zero (local_lift hf).1).comp
    (continuous_const.prodMk continuous_id : Continuous (fun y : Fin (0 + 1) → G => (Fin.elim0, y)))

private theorem differential_equivariant {n : ℕ} {f : Cochain G V n} (hf : f ∈ equivariantCochains G n) :
    differential n f ∈ equivariantCochains G (n + 1) := by
  intro g z
  exact equiv_vDiff (equiv_lift hf) g (Fin.elim0, z)

end GroupCochains
end P09Comparison

open P09Comparison

theorem solution {G : Type u} {V : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ContractibleSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DistribMulAction G V] [ContinuousSMul G V] :
    ∀ n : ℕ, Function.Bijective
      (cohomologyInclusion (continuousToGerm (G := G) (X := G) (V := V)) n) := by
  let S := continuousEquivariant G (X := G) (V := V)
  let T := germEquivariant G (X := G) (V := V)
  let incl : ∀ n, S n ≤ T n := continuousToGerm
  change ∀ n, Function.Bijective (cohomologyInclusion incl n)
  intro n
  have eq_mk {n : ℕ} (f : cocycles S n) :
      cohomologyInclusion incl n (QuotientAddGroup.mk f) =
        QuotientAddGroup.mk (cycleInclusion incl n f) := rfl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [eq_mk] at hz
    change QuotientAddGroup.mk (cycleInclusion incl n f) = QuotientAddGroup.mk 0 at hz
    have hm := QuotientAddGroup.eq_iff_sub_mem.mp hz
    rw [sub_zero] at hm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [sub_zero]
    cases n with
    | zero =>
      have hzero : cycleInclusion incl 0 f = 0 := hm
      change f = 0
      apply Subtype.ext
      exact congrArg (fun z : cocycles T 0 => z.val) hzero
    | succ k =>
      change ∃ b : T k, differential k b.val = f.val at hm
      obtain ⟨b, hb⟩ := hm
      change ∃ a : S k, differential k a.val = f.val
      cases k with
      | zero =>
        exact ⟨⟨b.val, ⟨cochain_zero_continuous b.val b.property, b.property.2⟩⟩, hb⟩
      | succ k =>
        have hd : Continuous (differential (k + 1) b.val) := hb.symm ▸ f.property.1.1
        obtain ⟨c, hc, hbc⟩ := cochain_smoothing k b.val b.property hd
        let a := b.val - differential k c
        have ha : a ∈ S (k + 1) :=
          ⟨hbc, (equivariantCochains G (k + 1)).sub_mem b.property.2
            (differential_equivariant hc.2)⟩
        exact ⟨⟨a, ha⟩, by dsimp only [a]; rw [map_sub, differential_sq, sub_zero, hb]⟩
  · intro z
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    cases n with
    | zero =>
      let c : cocycles S 0 := ⟨f.val, ⟨⟨cochain_zero_continuous f.val f.property.1,
        f.property.1.2⟩, f.property.2⟩⟩
      exact ⟨QuotientAddGroup.mk c, eq_mk c⟩
    | succ n =>
      have hd : differential (n + 1) f.val = 0 := f.property.2
      obtain ⟨b, hb, hfb⟩ := cochain_smoothing n f.val f.property.1
        (by rw [hd]; exact continuous_const)
      let g := f.val - differential n b
      have hg : g ∈ S (n + 1) := ⟨hfb, (equivariantCochains G (n + 1)).sub_mem f.property.1.2
        (differential_equivariant hb.2)⟩
      have hcg : g ∈ cocycles S (n + 1) := ⟨hg, by
        change differential (n + 1) g = 0
        dsimp only [g]
        rw [map_sub, hd, differential_sq, sub_zero]⟩
      let c : cocycles S (n + 1) := ⟨g, hcg⟩
      refine ⟨QuotientAddGroup.mk c, ?_⟩
      rw [eq_mk]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change ∃ a : T n, differential n a.val = g - f.val
      exact ⟨⟨-b, (T n).neg_mem hb⟩, by dsimp only [g]; rw [map_neg]; abel⟩
