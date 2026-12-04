-- Prove2me | solution 1 for MultiwayGap2325.Main.Supplement.affine_totalR_closed
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:44:28.072502+00:00
-- url     : https://prove2.me/submissions/d2fe0618-38d9-4fed-bf72-f4b47f929866

import Definitions.hex_06.hex_ec.Def_MultiwayGap2325_Main_Supplement_AffineData

/-!
Formalization of Theorem 6.1, equation (25) (total allowance R), of the integrality-gap
paper for minimum multiway cut (mission "An Integrality-Gap Lower Bound of 1.2325").
Only the top face `S = [q]` has nonzero allowance, the constant
`(q-1) · affineScale q T q / (qT - 1) = (q-1)!/(q! T^(q-2))`. In the pivot chart, `Ω_[q]` is the
unit simplex in `q-1` coordinates minus `q` pairwise disjoint corners `{x_j > T}` (disjoint
as `T > 1/2`), each a translate of the simplex of size `1-T` up to a null set, so its volume is
`(1 - q (1-T)^(q-1))/(q-1)!`. The simplex volume is proved by induction on the dimension with Fubini.
-/

open MeasureTheory Set
open scoped BigOperators

namespace MWGAffineAux

/-- Closed corner simplex of size `a`. -/
def simplex (ι : Type*) [Fintype ι] (a : ℝ) : Set (ι → ℝ) :=
  {y | (∀ k, 0 ≤ y k) ∧ ∑ k, y k ≤ a}

lemma simplex_closed (ι : Type*) [Fintype ι] (a : ℝ) : IsClosed (simplex ι a) := by
  simp only [simplex, setOf_and, setOf_forall]
  exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma simplex_empty {ι : Type*} [Fintype ι] {a : ℝ} (ha : a < 0) : simplex ι a = ∅ := by
  ext y
  simp only [simplex, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro h
  exact lt_of_lt_of_le ha (Finset.sum_nonneg fun k _ => h k)

lemma vol_simplex_fin (n : ℕ) : ∀ a : ℝ, 0 ≤ a →
    volume (simplex (Fin n) a) = ENNReal.ofReal (a ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro a ha
    have : simplex (Fin 0) a = univ := by ext y; simp [simplex, ha]
    rw [this]
    simp [MeasureTheory.volume_pi]
  | succ n ih =>
    intro a ha
    have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    set X : Set (ℝ × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ p.2 ∈ simplex (Fin n) (a - p.1)} with hX
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' X =
        simplex (Fin (n + 1)) a := by
      ext y
      simp only [hX, simplex, mem_preimage, mem_setOf_eq, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.removeNth_apply,
        Fin.succAbove_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨h0, h1⟩, by linarith⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0, h1, by linarith⟩
    have hXc : IsClosed X := by
      have : X = {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩
          ((⋂ k, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 k}) ∩ {p | ∑ k, p.2 k ≤ a - p.1}) := by
        ext p; simp [hX, simplex]
      rw [this]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    rw [← hpre, e.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_apply hXc.measurableSet]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' X) =
        (Icc 0 a).indicator (fun t => ENNReal.ofReal ((a - t) ^ n / n.factorial)) t := by
      intro t
      by_cases ht0 : 0 ≤ t
      · by_cases hta : t ≤ a
        · have : Prod.mk t ⁻¹' X = simplex (Fin n) (a - t) := by
            ext z; simp [hX, ht0]
          rw [this, ih _ (by linarith), indicator_of_mem (mem_Icc.2 ⟨ht0, hta⟩)]
        · have : Prod.mk t ⁻¹' X = ∅ := by
            ext z; simp [hX, ht0, simplex_empty (show a - t < 0 by linarith)]
          rw [this, indicator_of_notMem (by simp [mem_Icc]; intro; linarith)]
          simp
      · have : Prod.mk t ⁻¹' X = ∅ := by ext z; simp [hX, ht0]
        rw [this, indicator_of_notMem (by simp [mem_Icc]; intro h; linarith)]
        simp
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
          (fun x => x ^ n), integral_pow]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        have : 0 ≤ a - t := by linarith [ht.2]
        positivity

lemma vol_simplex (ι : Type*) [Fintype ι] (a : ℝ) (ha : 0 ≤ a) :
    volume (simplex ι a) =
      ENNReal.ofReal (a ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  set n := Fintype.card ι
  let f := Fintype.equivFin ι
  have e := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) f
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) f) ⁻¹' simplex (Fin n) a =
      simplex ι a := by
    ext y
    have hE : ∀ i, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) f y) (f i) = y i := by
      intro i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp only [simplex, mem_preimage, mem_setOf_eq]
    rw [f.surjective.forall, ← f.sum_comp]
    simp only [hE]
  rw [← hpre, e.measure_preimage_equiv, vol_simplex_fin n a ha]

lemma vol_simplex_lt (ι : Type*) [Fintype ι] (a : ℝ) (ha : 0 < a) :
    volume {y : ι → ℝ | (∀ k, 0 ≤ y k) ∧ ∑ k, y k < a} =
      ENNReal.ofReal (a ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  apply le_antisymm
  · rw [← vol_simplex ι a ha.le]
    exact measure_mono fun y hy => ⟨hy.1, hy.2.le⟩
  · have h0 : Filter.Tendsto (fun k : ℕ => a / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto
        (fun k : ℕ => ENNReal.ofReal ((a - a / ((k : ℝ) + 2)) ^ Fintype.card ι /
          (Fintype.card ι).factorial)) Filter.atTop
        (nhds (ENNReal.ofReal (a ^ Fintype.card ι / (Fintype.card ι).factorial))) := by
      apply ENNReal.tendsto_ofReal
      have := ((tendsto_const_nhds (x := a)).sub h0).pow (Fintype.card ι)
      simpa using this.div_const ((Fintype.card ι).factorial : ℝ)
    refine le_of_tendsto' h1 fun k => ?_
    have hk : 0 < a / ((k : ℝ) + 2) := by positivity
    rw [← vol_simplex ι _ (by
      rw [sub_nonneg]; exact div_le_self ha.le (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]))]
    exact measure_mono fun y hy => ⟨hy.1, by linarith [hy.2]⟩

/-- A corner `y j > T` of the unit simplex is a translate of the simplex of size `1 - T`. -/
lemma vol_corner {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (T : ℝ) (hT0 : 0 < T)
    (hT1 : T ≤ 1) :
    volume {y : ι → ℝ | y ∈ simplex ι 1 ∧ T < y j} =
      ENNReal.ofReal ((1 - T) ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  have hD : (· + -Pi.single j T) ⁻¹' simplex ι (1 - T) =
      {y : ι → ℝ | y ∈ simplex ι 1 ∧ T ≤ y j} := by
    ext y
    simp only [simplex, mem_preimage, mem_setOf_eq, Pi.add_apply, Pi.neg_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_pi_single']
    simp only [Finset.mem_univ, if_true]
    constructor
    · rintro ⟨h1, h2⟩
      have hj := h1 j
      simp only [Pi.single_eq_same] at hj
      refine ⟨⟨fun k => ?_, by linarith⟩, by linarith⟩
      by_cases hk : k = j
      · subst hk; linarith
      · have := h1 k; simpa [Pi.single_eq_of_ne hk] using this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun k => ?_, by linarith⟩
      by_cases hk : k = j
      · subst hk; simp; linarith
      · simpa [Pi.single_eq_of_ne hk] using h1 k
  have hC : {y : ι → ℝ | y ∈ simplex ι 1 ∧ T < y j} =
      {y : ι → ℝ | y ∈ simplex ι 1 ∧ T ≤ y j} \ {y | y j = T} := by
    ext y
    simp only [mem_setOf_eq, mem_diff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2.ne'⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, lt_of_le_of_ne h2 (Ne.symm h3)⟩
  rw [hC, measure_diff_null (by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) j T), ← hD,
    measure_preimage_add_right, vol_simplex ι _ (by linarith)]

/-- The truncated face is the unit simplex minus `card ι + 1` disjoint corners. -/
lemma vol_region (ι : Type*) [Fintype ι] [DecidableEq ι] (T : ℝ) (hT0 : 1 / 2 < T)
    (hT1 : T < 1) :
    (volume {y : ι → ℝ | (∀ k, 0 ≤ y k ∧ y k ≤ T) ∧ 0 ≤ 1 - ∑ k, y k ∧
      1 - ∑ k, y k ≤ T}).toReal =
      1 / (Fintype.card ι).factorial -
        (Fintype.card ι + 1) * ((1 - T) ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  set m := Fintype.card ι
  set Ω := {y : ι → ℝ | (∀ k, 0 ≤ y k ∧ y k ≤ T) ∧ 0 ≤ 1 - ∑ k, y k ∧ 1 - ∑ k, y k ≤ T}
  set P := {y : ι → ℝ | (∀ k, 0 ≤ y k) ∧ ∑ k, y k < 1 - T}
  set C := fun j : ι => {y : ι → ℝ | y ∈ simplex ι 1 ∧ T < y j}
  have hle : ∀ y : ι → ℝ, (∀ k, 0 ≤ y k) → ∀ j, y j ≤ ∑ k, y k :=
    fun y h j => Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ j)
  have hA : simplex ι 1 = Ω ∪ (P ∪ ⋃ j, C j) := by
    ext y
    simp only [simplex, Ω, P, C, mem_union, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨h0, hs⟩
      by_cases hP : ∑ k, y k < 1 - T
      · exact Or.inr (Or.inl ⟨h0, hP⟩)
      by_cases hC : ∃ j, T < y j
      · exact Or.inr (Or.inr (hC.imp fun j hj => ⟨⟨h0, hs⟩, hj⟩))
      push_neg at hC hP
      exact Or.inl ⟨fun k => ⟨h0 k, hC k⟩, by linarith, by linarith⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1⟩ | ⟨j, h, _⟩)
      · exact ⟨fun k => (h0 k).1, by linarith⟩
      · exact ⟨h0, by linarith⟩
      · exact h
  have hd1 : Disjoint Ω (P ∪ ⋃ j, C j) := by
    rw [Set.disjoint_left]
    rintro y ⟨h0, h1, h2⟩ (⟨_, h3⟩ | hy)
    · linarith
    · obtain ⟨j, -, hj⟩ := mem_iUnion.1 hy
      linarith [(h0 j).2]
  have hd2 : Disjoint P (⋃ j, C j) := by
    rw [Set.disjoint_left]
    rintro y ⟨h0, h1⟩ hy
    obtain ⟨j, -, hj⟩ := mem_iUnion.1 hy
    linarith [hle y h0 j]
  have hd3 : Pairwise (Function.onFun Disjoint C) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨⟨h0, hs⟩, hj⟩ ⟨-, hk⟩
    have : y j + y k ≤ ∑ l, y l := by
      rw [← Finset.sum_pair hjk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => h0 l)
    linarith
  have hCm : ∀ j, MeasurableSet (C j) := fun j =>
    (simplex_closed ι 1).measurableSet.inter
      (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  have hPm : MeasurableSet P := by
    have : P = {y : ι → ℝ | ∀ k, 0 ≤ y k} ∩ {y | ∑ k, y k < 1 - T} := rfl
    rw [this, setOf_forall]
    exact (isClosed_iInter fun k => isClosed_le continuous_const
      (continuous_apply k)).measurableSet.inter
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have key := congrArg volume hA
  rw [measure_union hd1 (hPm.union (MeasurableSet.iUnion hCm)),
    measure_union hd2 (MeasurableSet.iUnion hCm), measure_iUnion hd3 hCm, tsum_fintype,
    vol_simplex ι 1 zero_le_one, vol_simplex_lt ι _ (by linarith)] at key
  simp only [C, vol_corner _ T (by linarith) hT1.le, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at key
  have hfin : volume Ω ≠ ⊤ := by
    intro h; rw [h, top_add] at key; exact ENNReal.ofReal_ne_top key
  have hc : 0 ≤ (1 - T) ^ m / (m.factorial : ℝ) := by
    have : 0 ≤ 1 - T := by linarith
    positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hc (by positivity),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at key
  simp only [one_pow] at key
  linarith

open MultiwayGap2325.Main.Supplement

lemma pivot_mem {q : ℕ} (S : Face q) : pivot S ∈ S.val := Finset.min'_mem _ _

lemma card_coords {q : ℕ} (S : Face q) : Fintype.card (Coordinates S) = S.val.card - 1 := by
  rw [Fintype.card_subtype, ← Finset.card_erase_of_mem (pivot_mem S)]
  congr 1; ext j; simp [and_comm]

lemma omega_closed {q : ℕ} (T : ℝ) (S : Face q) : IsClosed (omega T S) := by
  have : omega T S = (⋂ i, ⋂ (_ : i ∉ S.val), {x : Vec q | x i = 0}) ∩
      {x | ∑ i ∈ S.val, x i = 1} ∩
      ⋂ i, ⋂ (_ : i ∈ S.val), ({x : Vec q | 0 ≤ x i} ∩ {x | x i ≤ T}) := by
    ext x; simp [omega, hull]
  rw [this]
  refine ((isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const))

lemma terminalFacet_closed {q : ℕ} (T : ℝ) (S : Face q) (i : Fin q) :
    IsClosed (terminalFacet T S i) :=
  (omega_closed T S).inter (isClosed_eq (continuous_apply i) continuous_const)

lemma lift_measurable {q : ℕ} (S : Face q) : Measurable (lift S) := by
  refine measurable_pi_lambda _ fun j => ?_
  simp only [lift]
  split_ifs
  · fun_prop
  · exact measurable_pi_apply _
  · exact measurable_const

lemma lift_preimage {q : ℕ} (T : ℝ) (S : Face q) :
    lift S ⁻¹' omega T S = {y : Coordinates S → ℝ | (∀ k, 0 ≤ y k ∧ y k ≤ T) ∧
      0 ≤ 1 - ∑ k, y k ∧ 1 - ∑ k, y k ≤ T} := by
  have hpv := pivot_mem S
  ext y
  set x := lift S y with hx
  have hxp : x (pivot S) = 1 - ∑ k, y k := by simp [hx, lift]
  have hxk : ∀ k : Coordinates S, x k.val = y k := by
    intro k
    obtain ⟨j, hjS, hjp⟩ := k
    simp [hx, lift, hjS, hjp]
  have hxout : ∀ j, j ∉ S.val → x j = 0 := by
    intro j hj
    have h1 : j ≠ pivot S := fun h => hj (h ▸ hpv)
    simp [hx, lift, h1, hj]
  have hrest : ∑ j ∈ S.val.erase (pivot S), x j = ∑ k, y k := by
    rw [Finset.sum_subtype (S.val.erase (pivot S))
      (p := fun j => j ∈ S.val ∧ j ≠ pivot S) (by intro j; simp; tauto)]
    exact Finset.sum_congr rfl fun k _ => hxk k
  have hsum : ∑ j ∈ S.val, x j = 1 := by
    rw [← Finset.add_sum_erase _ _ hpv, hrest, hxp]; ring
  simp only [mem_preimage, omega, hull, mem_setOf_eq]
  rw [← hx]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [← hxk k]; exact hb k.val k.property.1
    · rw [← hxp]; exact (hb _ hpv).1
    · rw [← hxp]; exact (hb _ hpv).2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨hxout, hsum⟩, fun j hj => ?_⟩
    by_cases hjp : j = pivot S
    · subst hjp; rw [hxp]; exact ⟨h1, h2⟩
    · rw [hxk ⟨j, hj, hjp⟩]; exact h0 _

lemma face_mass {q : ℕ} (T : ℝ) (hT0 : 1 / 2 < T) (hT1 : T < 1) (S : Face q) :
    (faceVolume T S).real univ =
      1 / (S.val.card - 1).factorial -
        ((S.val.card - 1 : ℕ) + 1) * ((1 - T) ^ (S.val.card - 1) / (S.val.card - 1).factorial) := by
  classical
  rw [Measure.real, faceVolume, Measure.restrict_apply_univ,
    Measure.map_apply (lift_measurable S) (omega_closed T S).measurableSet,
    lift_preimage, vol_region _ T hT0 hT1, card_coords]
end MWGAffineAux

open MultiwayGap2325.Main.Supplement MWGAffineAux

theorem solution (q : ℕ) (hq : 2 ≤ q) (T : ℝ)
    (hT0 : 1 / 2 < T) (hT1 : T < 1) :
    totalR T (affineData q T) = affineRClosed q T := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have hT : 0 < T := by linarith
  let U : Face (p + 2) := ⟨Finset.univ, by simp⟩
  rw [totalR, Finset.sum_eq_single U]
  · have hU : U.val = Finset.univ := rfl
    simp only [affineData, hU, if_true]
    rw [integral_const, smul_eq_mul, face_mass T hT0 hT1 U, hU, Finset.card_univ,
      Fintype.card_fin, show p + 2 - 1 = p + 1 by omega, affineRClosed, affineScale]
    simp only [Nat.sub_self, Nat.add_sub_cancel, Nat.factorial_zero]
    have hq : (p : ℝ) * T + 2 * T - 1 ≠ 0 := by nlinarith
    rw [Nat.factorial_succ (p + 1), Nat.factorial_succ p]
    push_cast
    rw [show ((p : ℝ) + 2) * T - 1 = (p : ℝ) * T + 2 * T - 1 by ring]
    generalize (p : ℝ) * T + 2 * T - 1 = u at hq ⊢
    have hf : (p.factorial : ℝ) ≠ 0 := by positivity
    have hTp : T ^ p ≠ 0 := by positivity
    have e1 : ∀ F D : ℝ, ((p : ℝ) + 2 - 1) * (u * F * 1 / D) / u = ((p : ℝ) + 1) * F / D := by
      intro F D
      rw [mul_one, mul_div_assoc, mul_div_assoc, mul_div_right_comm, div_self hq, one_mul]
      ring
    rw [e1]
    field_simp
    ring
  · intro S _ hS
    have : S.val ≠ Finset.univ := fun h => hS (Subtype.ext h)
    simp [affineData, this]
  · simp
