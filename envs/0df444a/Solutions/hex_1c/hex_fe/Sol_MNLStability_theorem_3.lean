-- Prove2me | solution 1 for MNLStability.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T20:35:35.815132+00:00
-- url     : https://prove2.me/submissions/002e4f88-767a-4da8-aed2-7037027a5165

import Mathlib
import Definitions.hex_1b.hex_69.Def_MNLStability_IsLaw
import Definitions.hex_b1.hex_e5.Def_MNLStability_IsUniversal
import Definitions.hex_8d.hex_92.Def_MNLStability_IsPriceOrder
import Definitions.hex_b7.hex_16.Def_MNLStability_family
import Theorems.hex_78.hex_ed.Thm_MNLStability_lemma_1
import Theorems.hex_7d.hex_95.Thm_MNLStability_lemma_2
import Theorems.hex_5c.hex_f3.Thm_MNLStability_lemma_6
import Theorems.hex_a7.hex_12.Thm_MNLStability_lemma_7
import Theorems.hex_29.hex_ab.Thm_MNLStability_claim_2
import Theorems.hex_d9.hex_fa.Thm_MNLStability_lemma_9

open scoped ENNReal BigOperators
open MNLStability

namespace SolTheorem3

/-! ### Part 1: Demand, `expX`, and `unitProb` helpers -/

private lemma pmf_toOuterMeasure_le_one {α : Type} (q : PMF α) (A : Set α) :
    q.toOuterMeasure A ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe q]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self A _ x

private lemma ennreal_tsum_finsetSum {α β : Type} (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' x, ∑ u ∈ s, f x u) = ∑ u ∈ s, ∑' x, f x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ENNReal.tsum_add, ih]

private lemma demand_le_init {n : ℕ} (wts : Weights n) (U : Fin n → ℕ) :
    ∀ (m : ℕ) (x : (Fin n → ℕ) × ℕ), x ∈ (demand wts U m).support → ∀ i, x.1 i ≤ U i
  | 0, x, hx, i => by
      simp [demand] at hx
      rw [hx]
      exact Nat.zero_le _
  | m + 1, x, hx, i => by
      rw [demand, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨y, hy, hstep⟩
      rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨o, ho, rfl⟩
      have hyU := demand_le_init wts U m y hy
      cases o with
      | none => exact hyU i
      | some j =>
        by_cases hij : i = j
        · subst hij
          have hpos : 0 < (U - y.1) i := by
            by_contra h0
            have h0' : (U - y.1) i = 0 := Nat.eq_zero_of_not_pos h0
            rw [step] at ho
            split_ifs at ho with hsum
            · simp [stepMass, h0'] at ho
            · simp at ho
          have hsub : 0 < U i - y.1 i := hpos
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
          exact hyU i

private lemma expXm_nonneg {n : ℕ} (wts : Weights n) (U : Fin n → ℕ) (m : ℕ) (i : Fin n) :
    0 ≤ expXm wts U m i := ENNReal.toReal_nonneg

private lemma expX_nonneg {n : ℕ} (wts : Weights n) (pM : ℕ →₀ ℝ) (hM : IsLaw pM)
    (U : Fin n → ℕ) (i : Fin n) : 0 ≤ expX wts pM U i := by
  unfold expX
  exact Finset.sum_nonneg fun m _ => mul_nonneg (hM.1 m) (expXm_nonneg wts U m i)

private lemma nat_eq_sum_Icc_ite (k K : ℕ) (hk : k ≤ K) :
    (k : ℝ≥0∞) = ∑ u ∈ Finset.Icc 1 K, if u ≤ k then (1 : ℝ≥0∞) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 K).filter (· ≤ k) = Finset.Icc 1 k := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  congr 1

private lemma expXm_eq_sum_prob {n : ℕ} (wts : Weights n) (U : Fin n → ℕ) (m : ℕ) (i : Fin n) :
    expXm wts U m i = ∑ u ∈ Finset.Icc 1 (U i), prob wts U m {x | u ≤ x.1 i} := by
  unfold expXm prob
  have htsum :
      (∑' x, demand wts U m x * ((x.1 i : ℕ) : ℝ≥0∞)) =
        ∑ u ∈ Finset.Icc 1 (U i), (demand wts U m).toOuterMeasure {x | u ≤ x.1 i} := by
    have hpt : ∀ x, demand wts U m x * ((x.1 i : ℕ) : ℝ≥0∞) =
        ∑ u ∈ Finset.Icc 1 (U i), if u ≤ x.1 i then demand wts U m x else 0 := by
      intro x
      by_cases hx : x ∈ (demand wts U m).support
      · rw [nat_eq_sum_Icc_ite (x.1 i) (U i) (demand_le_init wts U m x hx i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
      · have hx0 : demand wts U m x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [hx0]
    simp_rw [hpt]
    rw [ennreal_tsum_finsetSum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    simp [Set.indicator]
  rw [htsum, ENNReal.toReal_sum]
  intro u _
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one (demand wts U m) _)

private lemma expX_eq_sum_unitProb {n : ℕ} (wts : Weights n) (pM : ℕ →₀ ℝ)
    (U : Fin n → ℕ) (i : Fin n) :
    expX wts pM U i = ∑ u ∈ Finset.Icc 1 (U i), unitProb wts pM U i u := by
  unfold expX unitProb probM
  simp_rw [expXm_eq_sum_prob, Finset.mul_sum]
  exact Finset.sum_comm

private lemma unitProb_nonneg {n : ℕ} (wts : Weights n) (pM : ℕ →₀ ℝ) (hM : IsLaw pM)
    (U : Fin n → ℕ) (i : Fin n) (u : ℕ) : 0 ≤ unitProb wts pM U i u := by
  unfold unitProb probM prob
  exact Finset.sum_nonneg fun m _ => mul_nonneg (hM.1 m) ENNReal.toReal_nonneg

private lemma unitProb_mono_u {n : ℕ} (wts : Weights n) (pM : ℕ →₀ ℝ) (hM : IsLaw pM)
    (U : Fin n → ℕ) (i : Fin n) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    unitProb wts pM U i u₂ ≤ unitProb wts pM U i u₁ := by
  unfold unitProb probM prob
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hM.1 m)
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (pmf_toOuterMeasure_le_one _ _)) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  exact ENNReal.tsum_le_tsum fun x =>
    Set.indicator_le_indicator_of_subset (fun y hy => le_trans h hy) (fun _ => bot_le) x

private lemma unitProb_le_of_le_eq {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) :
    ∀ (k : ℕ) (U U' : Fin n → ℕ), (∀ j, U' j ≤ U j) → (∑ j, (U j - U' j)) = k →
      ∀ i u, U' i = U i → 1 ≤ u → u ≤ U i →
        unitProb wts pM U i u ≤ unitProb wts pM U' i u
  | 0, U, U', hle, hsum, i, u, _, _, _ => by
      have heq : U' = U := by
        funext j
        have hj0 : U j - U' j = 0 :=
          (Finset.sum_eq_zero_iff.1 hsum) j (Finset.mem_univ j)
        have := hle j
        omega
      rw [heq]
  | k + 1, U, U', hle, hsum, i, u, hi, hu1, huU => by
      have hex : ∃ d : Fin n, U' d < U d := by
        by_contra hall
        push Not at hall
        have hz : ∑ j : Fin n, (U j - U' j) = 0 := Finset.sum_eq_zero fun j _ => by
          have := hall j; omega
        omega
      rcases hex with ⟨d, hd⟩
      have hdi : d ≠ i := by
        intro h; subst h; omega
      let U₁ : Fin n → ℕ := U - Pi.single d 1
      have hle₁ : ∀ j, U' j ≤ U₁ j := by
        intro j
        show U' j ≤ U j - (Pi.single d 1 : Fin n → ℕ) j
        by_cases hjd : j = d
        · subst hjd; simp only [Pi.single_eq_same]; omega
        · simp only [Pi.single_eq_of_ne hjd, Nat.sub_zero]; exact hle j
      have hU₁i : U₁ i = U i := by
        show U i - (Pi.single d 1 : Fin n → ℕ) i = U i
        simp [Pi.single_eq_of_ne (Ne.symm hdi)]
      have hsum₁ : ∑ j, (U₁ j - U' j) = k := by
        have hstep : ∑ j, (U j - U' j) = (∑ j, (U₁ j - U' j)) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
          have h1 : U d - U' d = (U₁ d - U' d) + 1 := by
            show U d - U' d = ((U d - (Pi.single d 1 : Fin n → ℕ) d) - U' d) + 1
            simp only [Pi.single_eq_same]; omega
          have h2 : ∑ j ∈ Finset.univ.erase d, (U j - U' j) =
              ∑ j ∈ Finset.univ.erase d, (U₁ j - U' j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjd : j ≠ d := Finset.ne_of_mem_erase hj
            show U j - U' j = (U j - (Pi.single d 1 : Fin n → ℕ) j) - U' j
            simp [Pi.single_eq_of_ne hjd]
          rw [h1, h2]; omega
        omega
      have hL1 := lemma_1 wts hw pM hM U d (by omega) i u hu1 (by change u ≤ U₁ i; rwa [hU₁i])
      have hIH := unitProb_le_of_le_eq wts hw pM hM k U₁ U' hle₁ hsum₁ i u (by rw [hi, hU₁i]) hu1
        (by rwa [hU₁i])
      exact le_trans hL1 hIH

private lemma expX_le_of_le_eq {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) (U U' : Fin n → ℕ)
    (hle : ∀ j, U' j ≤ U j) (i : Fin n) (hi : U' i = U i) :
    expX wts pM U i ≤ expX wts pM U' i := by
  rw [expX_eq_sum_unitProb, expX_eq_sum_unitProb, hi]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  exact unitProb_le_of_le_eq wts hw pM hM (∑ j, (U j - U' j)) U U' hle rfl i u hi hu.1 hu.2

private lemma expX_eq_of_eq_stock_weight {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) (U : Fin n → ℕ) (i j : Fin n)
    (hwij : wts.w i = wts.w j) (hUij : U i = U j) :
    expX wts pM U i = expX wts pM U j := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [expX_eq_sum_unitProb, expX_eq_sum_unitProb, hUij]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    exact le_antisymm
      (lemma_2 wts hw pM hM U j i (Ne.symm hij) hwij.symm (le_of_eq hUij) u hu.1 (hUij ▸ hu.2))
      (lemma_2 wts hw pM hM U i j hij hwij (le_of_eq hUij.symm) u hu.1 hu.2)

private lemma expX_le_stock_mul_unitProb {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) (U : Fin n → ℕ) (i i₀ : Fin n)
    (hwii₀ : wts.w i = wts.w i₀) (hU : U i ≤ U i₀) :
    expX wts pM U i ≤ (U i : ℝ) * unitProb wts pM U i₀ 1 := by
  rw [expX_eq_sum_unitProb]
  by_cases hUi : U i = 0
  · simp [hUi]
  · have hUi1 : 1 ≤ U i := Nat.pos_of_ne_zero hUi
    calc ∑ u ∈ Finset.Icc 1 (U i), unitProb wts pM U i u
        ≤ ∑ _u ∈ Finset.Icc 1 (U i), unitProb wts pM U i₀ 1 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Icc] at hu
          have h1 := unitProb_mono_u wts pM hM U i hu.1
          by_cases heq : i = i₀
          · subst heq; exact h1
          · exact le_trans h1
              (lemma_2 wts hw pM hM U i₀ i (Ne.symm heq) hwii₀.symm hU 1 le_rfl hUi1)
      _ = (U i : ℝ) * unitProb wts pM U i₀ 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1

private lemma unitProb_one_le_expX {n : ℕ} (wts : Weights n) (pM : ℕ →₀ ℝ) (hM : IsLaw pM)
    (U : Fin n → ℕ) (i : Fin n) (hUi : 1 ≤ U i) :
    unitProb wts pM U i 1 ≤ expX wts pM U i := by
  rw [expX_eq_sum_unitProb]
  exact Finset.single_le_sum (fun u _ => unitProb_nonneg wts pM hM U i u)
    (Finset.mem_Icc.2 ⟨le_rfl, hUi⟩)

private lemma stepMass_sum_eq_one {n : ℕ} (wts : Weights n) (hw : wts.Pos) (V : Fin n → ℕ) :
    ∑ a, stepMass wts V a = 1 := by
  have hwsum_nn : 0 ≤ wts.wsum (inStock V) :=
    Finset.sum_nonneg fun j _ => le_of_lt (hw.2 j)
  have hZpos : 0 < wts.w0 + wts.wsum (inStock V) := add_pos_of_pos_of_nonneg hw.1 hwsum_nn
  rw [Fintype.sum_option]
  simp only [stepMass]
  have hsum_some : ∑ j : Fin n, (if 0 < V j then ENNReal.ofReal (wts.w j / (wts.w0 + wts.wsum (inStock V))) else 0) =
      ENNReal.ofReal (wts.wsum (inStock V) / (wts.w0 + wts.wsum (inStock V))) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j => 0 < V j) = inStock V := rfl
    rw [hfilt, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (le_of_lt (hw.2 j)) (le_of_lt hZpos))]
    congr 1
    rw [← Finset.sum_div]; rfl
  rw [hsum_some, ← ENNReal.ofReal_add (div_nonneg (le_of_lt hw.1) (le_of_lt hZpos))
      (div_nonneg hwsum_nn (le_of_lt hZpos))]
  rw [← add_div, div_self (ne_of_gt hZpos), ENNReal.ofReal_one]

private lemma prob_one_pos {n : ℕ} (wts : Weights n) (hw : wts.Pos) (U : Fin n → ℕ)
    (i : Fin n) (hUi : 0 < U i) :
    ∀ m : ℕ, 1 ≤ m → 0 < prob wts U m {x | 1 ≤ x.1 i}
  | 0, h => by omega
  | 1, _ => by
      unfold prob
      have hle : ENNReal.ofReal (wts.w i / (wts.w0 + wts.wsum (inStock U))) ≤
          (demand wts U 1).toOuterMeasure {x | 1 ≤ x.1 i} := by
        have hmem : (Pi.single i 1, 0) ∈ ({x : (Fin n → ℕ) × ℕ | 1 ≤ x.1 i}) := by
          simp
        calc ENNReal.ofReal (wts.w i / (wts.w0 + wts.wsum (inStock U)))
            = (step wts U) (some i) := by
              rw [step, dif_pos (stepMass_sum_eq_one wts hw U), PMF.ofFintype_apply, stepMass,
                  if_pos hUi]
          _ ≤ (demand wts U 1) (Pi.single i 1, 0) := by
              simp only [demand, PMF.pure_bind, PMF.map_apply]
              have hU0 : U - (0 : Fin n → ℕ) = U := by ext j; simp
              rw [hU0]
              refine le_trans ?_ (ENNReal.le_tsum (some i))
              simp
          _ ≤ (demand wts U 1).toOuterMeasure {x | 1 ≤ x.1 i} := by
              rw [PMF.toOuterMeasure_apply]
              refine le_trans ?_ (ENNReal.le_tsum (Pi.single i 1, 0))
              simp [Set.indicator, hmem]
      have hpos_r : 0 < wts.w i / (wts.w0 + wts.wsum (inStock U)) :=
        div_pos (hw.2 i) (add_pos_of_pos_of_nonneg hw.1
          (Finset.sum_nonneg fun j _ => le_of_lt (hw.2 j)))
      have hpos_e : 0 < (demand wts U 1).toOuterMeasure {x | 1 ≤ x.1 i} :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos_r) hle
      exact ENNReal.toReal_pos (ne_of_gt hpos_e)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _))
  | m + 2, _ => by
      have hprev := prob_one_pos wts hw U i hUi (m + 1) (by omega)
      refine lt_of_lt_of_le hprev ?_
      unfold prob
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)) ?_
      conv_rhs => rw [demand]
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : 1 ≤ x.1 i
      · simp only [Set.indicator_of_mem (show x ∈ {x : (Fin n → ℕ) × ℕ | 1 ≤ x.1 i} from hx)]
        have hone : ((step wts (U - x.1)).map fun
            | none => (x.1, x.2 + 1)
            | some j => (x.1 + Pi.single j 1, x.2)).toOuterMeasure {y | 1 ≤ y.1 i} = 1 := by
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : ((fun o : Option (Fin n) =>
              match o with | none => (x.1, x.2 + 1) | some j => (x.1 + Pi.single j 1, x.2)) ⁻¹'
              {y | 1 ≤ y.1 i}) = Set.univ := by
            ext o
            simp only [Set.mem_preimage, Set.mem_univ, iff_true]
            cases o with
            | none => exact hx
            | some j => show 1 ≤ (x.1 + (Pi.single j 1 : Fin n → ℕ)) i; simp only [Pi.add_apply]; omega
          rw [hpre, PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ]
          exact PMF.tsum_coe _
        have hmul : (demand wts U (m + 1)) x = (demand wts U (m + 1)) x *
            ((step wts (U - x.1)).map fun
              | none => (x.1, x.2 + 1)
              | some j => (x.1 + Pi.single j 1, x.2)).toOuterMeasure {y | 1 ≤ y.1 i} := by
          rw [hone, mul_one]
        exact le_of_eq hmul
      · simp [Set.indicator_of_notMem (show x ∉ {x : (Fin n → ℕ) × ℕ | 1 ≤ x.1 i} from hx)]

private lemma unitProb_one_pos {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) (U : Fin n → ℕ) (i : Fin n) (hUi : 0 < U i)
    (hex : ∃ j, 0 < expX wts pM U j) :
    0 < unitProb wts pM U i 1 := by
  rcases hex with ⟨j, hj⟩
  have hm : ∃ m ∈ pM.support, 0 < pM m ∧ 1 ≤ m := by
    by_contra hall
    push Not at hall
    have hz : expX wts pM U j = 0 := by
      unfold expX
      refine Finset.sum_eq_zero fun m hm' => ?_
      have hpm_pos : 0 < pM m := lt_of_le_of_ne (hM.1 m) (Ne.symm (Finsupp.mem_support_iff.1 hm'))
      have hm0 : m = 0 := by have := hall m hm' hpm_pos; omega
      subst hm0
      simp [expXm, demand]
    linarith
  rcases hm with ⟨m₀, hm₀s, hm₀p, hm₀1⟩
  unfold unitProb probM
  have hle : pM m₀ * prob wts U m₀ {x | 1 ≤ x.1 i} ≤
      ∑ m ∈ pM.support, pM m * prob wts U m {x | 1 ≤ x.1 i} :=
    Finset.single_le_sum (f := fun m => pM m * prob wts U m {x | 1 ≤ x.1 i})
      (fun m _ => mul_nonneg (hM.1 m) ENNReal.toReal_nonneg) hm₀s
  exact lt_of_lt_of_le (mul_pos hm₀p (prob_one_pos wts hw U i hUi m₀ hm₀1)) hle

/-! ### Part 2: Deterministic `Prog` combinator bounds -/

private def DetP {α : Type} (p : Prog α) (P : α → ℕ → Prop) : Prop :=
  ∀ s, ∃ a c, p.run s = PMF.pure (a, s + c) ∧ P a c

private lemma DetP_pure {α : Type} {a : α} {P : α → ℕ → Prop} (h : P a 0) :
    DetP (pure a) P := fun _ => ⟨a, 0, rfl, h⟩

private lemma DetP_charge {k : ℕ} {P : Unit → ℕ → Prop} (h : P () k) :
    DetP (charge k) P := fun _ => ⟨(), k, rfl, h⟩

private lemma DetP_opn {α : Type} {k : ℕ} {a : α} {P : α → ℕ → Prop} (h : P a k) :
    DetP (opn k a) P := fun s => ⟨a, k, by
  show (PMF.pure ((), s + k)).bind (fun x => PMF.pure (a, x.2)) = PMF.pure (a, s + k)
  rw [PMF.pure_bind], h⟩

private lemma DetP_weaken {α : Type} {p : Prog α} {P Q : α → ℕ → Prop}
    (hp : DetP p P) (h : ∀ a c, P a c → Q a c) : DetP p Q := fun s => by
  rcases hp s with ⟨a, c, heq, hP⟩
  exact ⟨a, c, heq, h a c hP⟩

private lemma DetP_bind' {α β : Type} {p : Prog α} {f : α → Prog β}
    {P : α → ℕ → Prop} {Q : α → ℕ → β → ℕ → Prop}
    (hp : DetP p P) (hf : ∀ a c₁, P a c₁ → DetP (f a) (Q a c₁)) :
    DetP (p >>= f) (fun b c => ∃ a c₁ c₂, P a c₁ ∧ Q a c₁ b c₂ ∧ c = c₁ + c₂) := by
  intro s
  rcases hp s with ⟨a, c₁, hp_eq, hP⟩
  rcases hf a c₁ hP (s + c₁) with ⟨b, c₂, hf_eq, hQ⟩
  refine ⟨b, c₁ + c₂, ?_, a, c₁, c₂, hP, hQ, rfl⟩
  show (p.run s).bind (fun x => (f x.1).run x.2) = PMF.pure (b, s + (c₁ + c₂))
  rw [hp_eq, PMF.pure_bind, hf_eq, add_assoc]

private lemma DetP_bind {α β : Type} {p : Prog α} {f : α → Prog β}
    {P : α → ℕ → Prop} {Q : α → ℕ → β → ℕ → Prop} {R : β → ℕ → Prop}
    (hp : DetP p P) (hf : ∀ a c₁, P a c₁ → DetP (f a) (Q a c₁))
    (hR : ∀ a c₁ b c₂, P a c₁ → Q a c₁ b c₂ → R b (c₁ + c₂)) :
    DetP (p >>= f) R :=
  DetP_weaken (DetP_bind' hp hf) fun b _ ⟨a, c₁, c₂, hP, hQ, heq⟩ => heq ▸ hR a c₁ b c₂ hP hQ

private lemma DetP_charge_bind {β : Type} {k : ℕ} {p : Prog β} {P Q : β → ℕ → Prop}
    (hp : DetP p P) (hQ : ∀ b c, P b c → Q b (k + c)) :
    DetP (charge k >>= fun _ => p) Q :=
  DetP_bind (DetP_charge (P := fun _ c => c = k) rfl)
    (Q := fun _ _ b c => P b c) (fun _ _ _ => hp)
    (fun _ _ b c₂ hc₁ hP => hc₁ ▸ hQ b c₂ hP)

private lemma DetP_opn_bind {α β : Type} {k : ℕ} {a : α} {f : α → Prog β}
    {P Q : β → ℕ → Prop}
    (hf : DetP (f a) P) (hQ : ∀ b c, P b c → Q b (k + c)) :
    DetP (opn k a >>= f) Q :=
  DetP_bind (DetP_opn (P := fun x c => x = a ∧ c = k) ⟨rfl, rfl⟩)
    (Q := fun _ _ b c => P b c) (fun _ _ h => h.1 ▸ hf)
    (fun _ _ b c₂ h hP => h.2 ▸ hQ b c₂ hP)

private lemma DetP_opn_bind_le {α β : Type} {k K : ℕ} {a : α} {f : α → Prog β} {A : β → Prop}
    (hf : DetP (f a) (fun b c => A b ∧ c ≤ K)) :
    DetP (opn k a >>= f) (fun b c => A b ∧ c ≤ k + K) :=
  DetP_opn_bind hf (fun _ _ ⟨hA, hc⟩ => ⟨hA, Nat.add_le_add_left hc k⟩)

private lemma DetP_foldP_acc {α γ : Type} (l : List α) (f : List γ → α → Prog (List γ))
    (E : α → γ → Prop) (L_step C_step : ℕ) (b : List γ)
    (hf : ∀ acc x, x ∈ l → DetP (f acc x) (fun acc' c =>
      (∀ v ∈ acc, v ∈ acc') ∧ (∀ v, E x v → v ∈ acc') ∧
      acc'.length ≤ acc.length + L_step ∧ c ≤ C_step)) :
    DetP (foldP l f b) (fun acc' c =>
      (∀ v ∈ b, v ∈ acc') ∧ (∀ x ∈ l, ∀ v, E x v → v ∈ acc') ∧
      acc'.length ≤ b.length + l.length * L_step ∧ c ≤ l.length * (1 + C_step)) := by
  induction l generalizing b with
  | nil =>
      exact DetP_pure ⟨fun _ h => h, fun _ hx => by simp at hx, by simp, by simp⟩
  | cons a t ih =>
      simp only [foldP]
      refine DetP_charge_bind (DetP_bind' (hf b a List.mem_cons_self) fun b' _ _ =>
        ih b' (fun acc x hx => hf acc x (List.mem_cons_of_mem a hx))) ?_
      rintro acc' c ⟨b', c₁, c₂, ⟨hsub1, hE1, hlen1, hc1⟩, ⟨hsub2, hE2, hlen2, hc2⟩, rfl⟩
      refine ⟨fun v hv => hsub2 v (hsub1 v hv), ?_, ?_, ?_⟩
      · intro x hx v hv
        rcases List.mem_cons.1 hx with rfl | hxt
        · exact hsub2 v (hE1 v hv)
        · exact hE2 x hxt v hv
      · simp only [List.length_cons]
        have : (t.length + 1) * L_step = L_step + t.length * L_step := by ring
        omega
      · simp only [List.length_cons]
        have : (t.length + 1) * (1 + C_step) = 1 + C_step + t.length * (1 + C_step) := by ring
        omega

private lemma hockey_stick (k B : ℕ) :
    ∑ x ∈ Finset.range (B + 1), (B - x + k).choose k = (B + k + 1).choose (k + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih, add_comm ((B + k + 1).choose (k + 1))]
      have h := Nat.choose_succ_succ (B + 1 + k) k
      have heq2 : B + k + 1 = B + 1 + k := by omega
      rw [heq2]
      exact h.symm

private lemma le_choose_add (B k : ℕ) : B + 1 ≤ (B + k + 1).choose (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h : (B + (k + 1) + 1).choose (k + 1 + 1) =
          (B + k + 1).choose (k + 1) + (B + k + 1).choose (k + 1 + 1) := by
        have := Nat.choose_succ_succ (B + k + 1) (k + 1)
        have h1 : B + (k + 1) + 1 = B + k + 1 + 1 := by omega
        rw [h1]; exact this
      exact le_trans ih (by rw [h]; exact Nat.le_add_right _ _)

private lemma choose_add_mono (a : ℕ) {k L : ℕ} (hk : k ≤ L) :
    (a + k).choose k ≤ (a + L).choose L := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine le_trans ih ?_
      have h1 : (a + (m + 1)).choose (m + 1) = (a + m).choose m + (a + m).choose (m + 1) := by
        have := Nat.choose_succ_succ (a + m) m
        have heq : a + (m + 1) = a + m + 1 := by omega
        rw [heq]; exact this
      rw [h1]
      exact Nat.le_add_right _ _

private lemma DetP_foldComps_acc {γ : Type} :
    ∀ (k B : ℕ) (f : List γ → List ℕ → Prog (List γ))
      (E : List ℕ → γ → Prop) (L_step C_step : ℕ) (b : List γ),
      (∀ acc μ, μ.length = k → μ.sum ≤ B → DetP (f acc μ) (fun acc' c =>
        (∀ v ∈ acc, v ∈ acc') ∧ (∀ v, E μ v → v ∈ acc') ∧
        acc'.length ≤ acc.length + L_step ∧ c ≤ C_step)) →
      DetP (foldComps k B f b) (fun acc' c =>
        (∀ v ∈ b, v ∈ acc') ∧
        (∀ μ, μ.length = k → μ.sum ≤ B → ∀ v, E μ v → v ∈ acc') ∧
        acc'.length ≤ b.length + (B + k).choose k * L_step ∧
        c ≤ (B + k).choose k * (k + 1 + C_step))
  | 0, B, f, E, L_step, C_step, b, hf => by
      simp only [foldComps]
      refine DetP_weaken (hf b [] rfl (Nat.zero_le B)) ?_
      intro acc' c ⟨hsub, hE, hlen, hc⟩
      refine ⟨hsub, ?_, by simpa using hlen, by simp; omega⟩
      intro μ hlenμ _ v hv
      have hμ : μ = [] := List.eq_nil_of_length_eq_zero hlenμ
      subst hμ; exact hE v hv
  | k + 1, B, f, E, L_step, C_step, b, hf => by
      simp only [foldComps]
      have hfold : ∀ (l : List ℕ) (b₀ : List γ), (∀ x ∈ l, x ≤ B) →
          DetP (foldP l (fun acc x => foldComps k (B - x) (fun b' s => f b' (x :: s)) acc) b₀)
            (fun acc' c =>
              (∀ v ∈ b₀, v ∈ acc') ∧
              (∀ x ∈ l, ∀ s, s.length = k → s.sum ≤ B - x → ∀ v, E (x :: s) v → v ∈ acc') ∧
              acc'.length ≤ b₀.length + (l.map fun x => (B - x + k).choose k).sum * L_step ∧
              c ≤ l.length + (l.map fun x => (B - x + k).choose k).sum * (k + 1 + C_step)) := by
        intro l
        induction l with
        | nil =>
            intro b₀ _
            exact DetP_pure ⟨fun _ h => h, fun _ hx => by simp at hx, by simp, by simp⟩
        | cons x t iht =>
            intro b₀ hl
            have hxB : x ≤ B := hl x List.mem_cons_self
            simp only [foldP]
            have hstep := DetP_foldComps_acc k (B - x) (fun b' s => f b' (x :: s))
              (fun s v => E (x :: s) v) L_step C_step b₀
              (fun acc s hs hsum => hf acc (x :: s) (by simp [hs]) (by simp; omega))
            refine DetP_charge_bind (DetP_bind' hstep fun b₁ _ _ =>
              iht b₁ (fun y hy => hl y (List.mem_cons_of_mem x hy))) ?_
            rintro acc' c ⟨b₁, c₁, c₂, ⟨hsub1, hE1, hlen1, hc1⟩, ⟨hsub2, hE2, hlen2, hc2⟩, rfl⟩
            refine ⟨fun v hv => hsub2 v (hsub1 v hv), ?_, ?_, ?_⟩
            · intro y hy s hs hsum v hv
              rcases List.mem_cons.1 hy with rfl | hyt
              · exact hsub2 v (hE1 s hs hsum v hv)
              · exact hE2 y hyt s hs hsum v hv
            · simp only [List.map_cons, List.sum_cons, add_mul]; omega
            · simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega
      refine DetP_weaken (hfold (List.range (B + 1)) b (fun x hx => by
        rw [List.mem_range] at hx; omega)) ?_
      intro acc' c ⟨hsub, hE, hlen, hc⟩
      have hsum_eq : ((List.range (B + 1)).map fun x => (B - x + k).choose k).sum =
          (B + (k + 1)).choose (k + 1) := by
        have h1 : ((List.range (B + 1)).map fun x => (B - x + k).choose k).sum =
            ∑ x ∈ Finset.range (B + 1), (B - x + k).choose k := by
          rw [← List.sum_toFinset _ (List.nodup_range)]
          simp [List.toFinset_range]
        rw [h1, hockey_stick]
        congr 1
      rw [hsum_eq] at hlen hc
      rw [List.length_range] at hc
      refine ⟨hsub, ?_, hlen, ?_⟩
      · intro μ hlenμ hsumμ v hv
        cases μ with
        | nil => simp at hlenμ
        | cons x s =>
          simp only [List.length_cons, List.sum_cons] at hlenμ hsumμ
          exact hE x (List.mem_range.2 (by omega)) s (by omega) (by omega) v hv
      · have hle : B + 1 ≤ (B + (k + 1)).choose (k + 1) := by
          have := le_choose_add B k
          have heq : B + (k + 1) = B + k + 1 := by omega
          rw [heq]; exact this
        have hmul : (B + (k + 1)).choose (k + 1) * (k + 1 + 1 + C_step) =
            (B + (k + 1)).choose (k + 1) + (B + (k + 1)).choose (k + 1) * (k + 1 + C_step) := by
          ring
        omega

private lemma intRange_eq_map (lo hi : ℤ) :
    intRange lo hi = (List.range (hi - lo + 1).toNat).map fun (k : ℕ) => lo + (k : ℤ) := by
  unfold intRange
  have hgen : ∀ l : List ℕ,
      (do let a ← l; pure (a : ℤ)).map (fun k => lo + k) = l.map (fun (k : ℕ) => lo + (k : ℤ)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        show (lo + (a : ℤ)) :: (do let a ← t; pure (a : ℤ)).map (fun k => lo + k) =
          (lo + (a : ℤ)) :: t.map (fun (k : ℕ) => lo + (k : ℤ))
        rw [ih]
  exact hgen _

private lemma intRange_len (lo hi : ℤ) (h : lo ≤ hi) :
    (intRange lo hi).length = (hi - lo).toNat + 1 := by
  rw [intRange_eq_map, List.length_map, List.length_range]
  omega

private lemma mem_intRange_iff (lo hi x : ℤ) :
    x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  rw [intRange_eq_map, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x - lo).toNat, List.mem_range.2 (by omega), by omega⟩

private lemma hockey_stick_asc (k d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (i + k).choose k = (d + k + 1).choose (k + 1) := by
  have h := hockey_stick k d
  rw [← h]
  have hrev := Finset.sum_range_reflect (fun x => (x + k).choose k) (d + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  congr 1

private lemma DetP_foldNoninc_acc {γ : Type} :
    ∀ (k : ℕ) (lo hi : ℤ), lo ≤ hi →
      ∀ (f : List γ → List ℤ → Prog (List γ))
        (E : List ℤ → γ → Prop) (L_step C_step : ℕ) (b : List γ),
        (∀ acc ν, ν.length = k → (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) → ν.Pairwise (· ≥ ·) →
          DetP (f acc ν) (fun acc' c =>
            (∀ v ∈ acc, v ∈ acc') ∧ (∀ v, E ν v → v ∈ acc') ∧
            acc'.length ≤ acc.length + L_step ∧ c ≤ C_step)) →
        DetP (foldNoninc k lo hi f b) (fun acc' c =>
          (∀ v ∈ b, v ∈ acc') ∧
          (∀ ν, ν.length = k → (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) → ν.Pairwise (· ≥ ·) →
            ∀ v, E ν v → v ∈ acc') ∧
          acc'.length ≤ b.length + ((hi - lo).toNat + k).choose k * L_step ∧
          c ≤ ((hi - lo).toNat + k).choose k * (k + 1 + C_step))
  | 0, lo, hi, _, f, E, L_step, C_step, b, hf => by
      simp only [foldNoninc]
      refine DetP_weaken (hf b [] rfl (fun _ h => by simp at h) List.Pairwise.nil) ?_
      intro acc' c ⟨hsub, hE, hlen, hc⟩
      refine ⟨hsub, ?_, by simpa using hlen, by simp; omega⟩
      intro ν hlenν _ _ v hv
      have hν : ν = [] := List.eq_nil_of_length_eq_zero hlenν
      subst hν; exact hE v hv
  | k + 1, lo, hi, hlohi, f, E, L_step, C_step, b, hf => by
      simp only [foldNoninc]
      have hfold : ∀ (l : List ℤ) (b₀ : List γ), (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) →
          DetP (foldP l (fun acc x => foldNoninc k lo x (fun b' s => f b' (x :: s)) acc) b₀)
            (fun acc' c =>
              (∀ v ∈ b₀, v ∈ acc') ∧
              (∀ x ∈ l, ∀ s, s.length = k → (∀ z ∈ s, lo ≤ z ∧ z ≤ x) → s.Pairwise (· ≥ ·) →
                ∀ v, E (x :: s) v → v ∈ acc') ∧
              acc'.length ≤ b₀.length + (l.map fun x => ((x - lo).toNat + k).choose k).sum * L_step ∧
              c ≤ l.length + (l.map fun x => ((x - lo).toNat + k).choose k).sum * (k + 1 + C_step)) := by
        intro l
        induction l with
        | nil =>
            intro b₀ _
            exact DetP_pure ⟨fun _ h => h, fun _ hx => by simp at hx, by simp, by simp⟩
        | cons x t iht =>
            intro b₀ hl
            have hx := hl x List.mem_cons_self
            simp only [foldP]
            have hstep := DetP_foldNoninc_acc k lo x hx.1 (fun b' s => f b' (x :: s))
              (fun s v => E (x :: s) v) L_step C_step b₀ (fun acc s hs hsb hsp =>
                hf acc (x :: s) (by simp [hs])
                  (fun z hz => by
                    rcases List.mem_cons.1 hz with rfl | hzs
                    · exact hx
                    · have := hsb z hzs; omega)
                  (List.pairwise_cons.2 ⟨fun z hzs => (hsb z hzs).2, hsp⟩))
            refine DetP_charge_bind (DetP_bind' hstep fun b₁ _ _ =>
              iht b₁ (fun y hy => hl y (List.mem_cons_of_mem x hy))) ?_
            rintro acc' c ⟨b₁, c₁, c₂, ⟨hsub1, hE1, hlen1, hc1⟩, ⟨hsub2, hE2, hlen2, hc2⟩, rfl⟩
            refine ⟨fun v hv => hsub2 v (hsub1 v hv), ?_, ?_, ?_⟩
            · intro y hy s hs hsb hsp v hv
              rcases List.mem_cons.1 hy with rfl | hyt
              · exact hsub2 v (hE1 s hs hsb hsp v hv)
              · exact hE2 y hyt s hs hsb hsp v hv
            · simp only [List.map_cons, List.sum_cons, add_mul]; omega
            · simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega
      refine DetP_weaken (hfold (intRange lo hi) b (fun x hx => (mem_intRange_iff lo hi x).1 hx)) ?_
      intro acc' c ⟨hsub, hE, hlen, hc⟩
      set d := (hi - lo).toNat
      have hsum_eq : ((intRange lo hi).map fun x => ((x - lo).toNat + k).choose k).sum =
          (d + (k + 1)).choose (k + 1) := by
        have hmap : ((intRange lo hi).map fun x => ((x - lo).toNat + k).choose k) =
            (List.range (d + 1)).map (fun i => (i + k).choose k) := by
          rw [intRange_eq_map, List.map_map]
          have hlen_eq : (hi - lo + 1).toNat = d + 1 := by omega
          rw [hlen_eq]
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply]
          congr 2; omega
        rw [hmap]
        have h1 : ((List.range (d + 1)).map fun i => (i + k).choose k).sum =
            ∑ i ∈ Finset.range (d + 1), (i + k).choose k := by
          rw [← List.sum_toFinset _ (List.nodup_range)]
          simp [List.toFinset_range]
        rw [h1, hockey_stick_asc]
        congr 1
      rw [hsum_eq] at hlen hc
      rw [intRange_len lo hi hlohi] at hc
      refine ⟨hsub, ?_, hlen, ?_⟩
      · intro ν hlenν hνb hνp v hv
        cases ν with
        | nil => simp at hlenν
        | cons x s =>
          simp only [List.length_cons] at hlenν
          rcases List.pairwise_cons.1 hνp with ⟨hxs, hsp⟩
          have hx := hνb x List.mem_cons_self
          exact hE x ((mem_intRange_iff lo hi x).2 hx) s (by omega)
            (fun z hz => ⟨(hνb z (List.mem_cons_of_mem x hz)).1, hxs z hz⟩) hsp v hv
      · have hle : d + 1 ≤ (d + (k + 1)).choose (k + 1) := by
          have := le_choose_add d k
          have heq : d + (k + 1) = d + k + 1 := by omega
          rw [heq]; exact this
        have hmul : (d + (k + 1)).choose (k + 1) * (k + 1 + 1 + C_step) =
            (d + (k + 1)).choose (k + 1) + (d + (k + 1)).choose (k + 1) * (k + 1 + C_step) := by
          ring
        omega

private lemma DetP_foldSubsets_acc {α γ : Type} (l : List α)
    (f : List γ → List α → Prog (List γ))
    (E : List α → γ → Prop) (L_step C_step : ℕ) (b : List γ)
    (hf : ∀ acc Λ, Λ.Sublist l → DetP (f acc Λ) (fun acc' c =>
      (∀ v ∈ acc, v ∈ acc') ∧ (∀ v, E Λ v → v ∈ acc') ∧
      acc'.length ≤ acc.length + L_step ∧ c ≤ C_step)) :
    DetP (foldSubsets l f b) (fun acc' c =>
      (∀ v ∈ b, v ∈ acc') ∧ (∀ Λ, Λ.Sublist l → ∀ v, E Λ v → v ∈ acc') ∧
      acc'.length ≤ b.length + 2 ^ l.length * L_step ∧
      c + 1 ≤ 2 ^ l.length * (1 + C_step)) := by
  induction l generalizing b f E with
  | nil =>
      simp only [foldSubsets]
      refine DetP_weaken (hf b [] List.Sublist.slnil) ?_
      intro acc' c ⟨hsub, hE, hlen, hc⟩
      refine ⟨hsub, ?_, by simpa using hlen, by simp; omega⟩
      intro Λ hΛ v hv
      have hnil : Λ = [] := List.sublist_nil.1 hΛ
      subst hnil; exact hE v hv
  | cons a t ih =>
      simp only [foldSubsets]
      have h1 := ih f E b (fun acc Λ hΛ => hf acc Λ (List.Sublist.cons a hΛ))
      refine DetP_charge_bind (DetP_bind' h1 fun b' _ _ =>
        ih (fun b'' s => f b'' (a :: s)) (fun s v => E (a :: s) v) b'
          (fun acc s hs => hf acc (a :: s) (List.Sublist.cons_cons a hs))) ?_
      rintro acc' c ⟨b', c₁, c₂, ⟨hsub1, hE1, hlen1, hc1⟩, ⟨hsub2, hE2, hlen2, hc2⟩, rfl⟩
      refine ⟨fun v hv => hsub2 v (hsub1 v hv), ?_, ?_, ?_⟩
      · intro Λ hΛ v hv
        cases hΛ with
        | cons _ hΛ' => exact hsub2 v (hE1 Λ hΛ' v hv)
        | cons_cons _ hΛ' => exact hE2 _ hΛ' v hv
      · simp only [List.length_cons, pow_succ]
        have : 2 ^ t.length * 2 * L_step = 2 ^ t.length * L_step + 2 ^ t.length * L_step := by ring
        omega
      · simp only [List.length_cons, pow_succ]
        have : 2 ^ t.length * 2 * (1 + C_step) =
            2 ^ t.length * (1 + C_step) + 2 ^ t.length * (1 + C_step) := by ring
        omega

private lemma DetP_append_map {α β : Type} (l : List α) (g : α → β) (cost : ℕ → α → ℕ)
    (K : ℕ) (init : List β) (hcost : ∀ len a, a ∈ l → len ≤ init.length + l.length → cost len a ≤ K) :
    DetP (foldP l (fun acc a => opn (cost acc.length a) (acc ++ [g a])) init)
      (fun res c => res = init ++ l.map g ∧ c ≤ l.length * (1 + K)) := by
  induction l generalizing init with
  | nil => exact DetP_pure ⟨by simp, by simp⟩
  | cons a t ih =>
      simp only [foldP]
      refine DetP_charge_bind (DetP_opn_bind (P := fun res c => res = (init ++ [g a]) ++ t.map g ∧ c ≤ t.length * (1 + K))
        (Q := fun res c => res = init ++ (a :: t).map g ∧ c ≤ K + t.length * (1 + K))
        (ih (init ++ [g a]) fun len x hx hlen =>
        hcost len x (List.mem_cons_of_mem a hx)
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega))
        (fun res c ⟨hres, hc⟩ => ⟨by simp [hres],
          Nat.add_le_add (hcost init.length a List.mem_cons_self (by simp)) hc⟩)) ?_
      intro res c ⟨hres, hc⟩
      refine ⟨hres, ?_⟩
      simp only [List.length_cons]
      have : (t.length + 1) * (1 + K) = 1 + K + t.length * (1 + K) := by ring
      omega

private lemma DetP_emitCandidate {n : ℕ} (ord : List (Fin n)) (rs : List ℝ) (e : ℝ) (L : ℕ)
    (Rt : ℝ) (Λ : List ℕ) (μ : List ℕ) (ν : List ℤ) (acc : List (Fin n → ℕ))
    (M_nu : ℕ) (hord : ord.length ≤ n) (hrs : rs.length = ord.length)
    (hΛ : Λ.length ≤ L) (hμ : μ.length = Λ.length) (hν : ν.length = Λ.length)
    (hν_abs : ∀ z ∈ ν, z.natAbs ≤ M_nu) :
    DetP (emitCandidate ord rs e L Rt Λ μ ν acc) (fun acc' c =>
      (∀ v ∈ acc, v ∈ acc') ∧
      (∀ ks, greedyLengths rs ((μ.zip ν).map fun p => (p.1 : ℝ) * (e / L) * Rt / (1 + e) ^ p.2) =
          some ks → stepVec ord Λ ks ∈ acc') ∧
      acc'.length ≤ acc.length + 1 ∧
      c ≤ L * (L + M_nu + 7) + 2 * (n + L + 1) + 2 * (n + n + 1) + 1) := by
  unfold emitCandidate
  have hzip_len : (μ.zip ν).length ≤ L := by
    simp only [List.length_zip, hμ, hν, min_self]; exact hΛ
  have htaus : DetP
      (foldP (μ.zip ν) (fun ts p => opn (ts.length + p.2.natAbs + 6)
        (ts ++ [(p.1 : ℝ) * (e / L) * Rt / (1 + e) ^ p.2])) [])
      (fun ts c => ts = (μ.zip ν).map (fun p => (p.1 : ℝ) * (e / L) * Rt / (1 + e) ^ p.2) ∧
        c ≤ L * (L + M_nu + 7)) := by
    refine DetP_weaken (DetP_append_map (μ.zip ν)
      (fun p => (p.1 : ℝ) * (e / L) * Rt / (1 + e) ^ p.2)
      (fun len p => len + p.2.natAbs + 6) (L + M_nu + 6) [] ?_) ?_
    · intro len p hp hlen
      have hp2 : p.2 ∈ ν := (List.of_mem_zip hp).2
      have habs := hν_abs p.2 hp2
      simp only [List.length_nil, zero_add] at hlen
      omega
    · intro ts c ⟨hts, hc⟩
      refine ⟨by simpa using hts, ?_⟩
      have heq : 1 + (L + M_nu + 6) = L + M_nu + 7 := by omega
      rw [heq] at hc
      exact le_trans hc (Nat.mul_le_mul_right _ hzip_len)
  refine DetP_weaken (DetP_bind' htaus fun ts _ hts =>
    DetP_opn_bind (k := 2 * (rs.length + ts.length + 1)) (a := greedyLengths rs ts)
      (P := fun (acc' : List (Fin n → ℕ)) c =>
        (∀ v ∈ acc, v ∈ acc') ∧
        (∀ ks, greedyLengths rs ts = some ks → stepVec ord Λ ks ∈ acc') ∧
        acc'.length ≤ acc.length + 1 ∧ c ≤ 2 * (n + n + 1) + 1)
      (Q := fun (acc' : List (Fin n → ℕ)) c =>
        (∀ v ∈ acc, v ∈ acc') ∧
        (∀ ks, greedyLengths rs ts = some ks → stepVec ord Λ ks ∈ acc') ∧
        acc'.length ≤ acc.length + 1 ∧ c ≤ 2 * (n + L + 1) + 2 * (n + n + 1) + 1)
      (by
        cases hks : greedyLengths rs ts with
        | none => exact DetP_pure ⟨fun _ h => h, fun _ h => by simp at h, by omega, by omega⟩
        | some ks' =>
            refine DetP_opn_bind (DetP_opn (P := fun acc' c => acc' = stepVec ord Λ ks' :: acc ∧ c = 1)
              ⟨rfl, rfl⟩) ?_
            intro acc' c ⟨hacc', hc⟩
            refine ⟨fun v hv => hacc' ▸ List.mem_cons_of_mem _ hv, ?_, ?_, ?_⟩
            · intro ks'' hsome
              have hEq : ks' = ks'' := Option.some.inj hsome
              rw [hacc', ← hEq]; exact List.mem_cons_self
            · rw [hacc', List.length_cons]
            · omega)
      (fun acc' c ⟨h1, h2, h3, h4⟩ => by
        have hts_len : ts.length ≤ L := by rw [hts.1, List.length_map]; exact hzip_len
        exact ⟨h1, h2, h3, by omega⟩)) ?_
  rintro acc' _ ⟨ts, c₁, c₂, ⟨hts_eq, hc₁⟩, ⟨h1, h2, h3, hc₂⟩, rfl⟩
  exact ⟨h1, hts_eq ▸ h2, h3, by omega⟩

/-! ### Part 3: `levelList` is `(1 + e)`-spaced -/

private lemma levelList_props (e : ℝ) (he : 0 < e) (C J : ℕ) (hC : 1 ≤ C)
    (hJ : Real.log C / Real.log (1 + e) ≤ J) :
    let Hl := levelList e C J
    let H := Hl.toFinset
    Hl.Nodup ∧ Hl.Pairwise (· > ·) ∧ Hl = (H.sort (· ≤ ·)).reverse ∧
    2 ≤ Hl.length ∧ Hl.length ≤ J + 3 ∧ IsSpaced e C H := by
  intro Hl H
  set S : Finset ℕ := insert 0 (insert C
    (((List.range (J + 1)).map fun j => ⌈(1 + e) ^ j⌉₊).filter (· ≤ C)).toFinset)
  have hHl_eq : Hl = (S.sort (· ≤ ·)).reverse := rfl
  have hH_eq : H = S := by
    ext x
    simp [H, hHl_eq]
  have hnodup : Hl.Nodup := by
    rw [hHl_eq]
    exact List.nodup_reverse.2 (Finset.sort_nodup _ _)
  have hpair : Hl.Pairwise (· > ·) := by
    rw [hHl_eq, List.pairwise_reverse]
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact (List.pairwise_and_iff.2 ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlen_ge : 2 ≤ Hl.length := by
    rw [hHl_eq, List.length_reverse, Finset.length_sort]
    have hsub : ({0, C} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hcard2 : ({0, C} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact hcard2 ▸ Finset.card_le_card hsub
  have hlen_le : Hl.length ≤ J + 3 := by
    rw [hHl_eq, List.length_reverse, Finset.length_sort]
    set T := (((List.range (J + 1)).map fun j => ⌈(1 + e) ^ j⌉₊).filter (· ≤ C)).toFinset
    have hS_eq : S = insert 0 (insert C T) := rfl
    have h1 := Finset.card_insert_le 0 (insert C T)
    have h2 := Finset.card_insert_le C T
    have h3 : T.card ≤ J + 1 := by
      calc T.card ≤ (((List.range (J + 1)).map fun j => ⌈(1 + e) ^ j⌉₊).filter (· ≤ C)).length :=
            List.toFinset_card_le _
        _ ≤ ((List.range (J + 1)).map fun j => ⌈(1 + e) ^ j⌉₊).length := List.length_filter_le _ _
        _ = J + 1 := by simp
    rw [hS_eq]
    omega
  have hspaced : IsSpaced e C H := by
    rw [hH_eq]
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro h hh
      simp only [S, Finset.mem_insert, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hh
      rcases hh with rfl | rfl | ⟨_, hle⟩
      · exact Nat.zero_le C
      · exact le_rfl
      · exact hle
    · intro c hc1 hcC
      let A : Finset ℕ := (Finset.range (J + 1)).filter fun j => ⌈(1 + e) ^ j⌉₊ ≤ c
      have h0A : 0 ∈ A := by
        simp [A]
        omega
      let j := A.max' ⟨0, h0A⟩
      have hjA : j ∈ A := Finset.max'_mem A ⟨0, h0A⟩
      have hj_le_J : j ≤ J := by
        have := (Finset.mem_filter.1 hjA).1
        rw [Finset.mem_range] at this; omega
      have hj_ceil : ⌈(1 + e) ^ j⌉₊ ≤ c := (Finset.mem_filter.1 hjA).2
      have hmemS : ⌈(1 + e) ^ j⌉₊ ∈ S := by
        simp only [S, Finset.mem_insert, List.mem_toFinset, List.mem_filter, List.mem_map,
          List.mem_range, decide_eq_true_eq]
        right; right
        exact ⟨⟨j, by omega, rfl⟩, le_trans hj_ceil hcC⟩
      have hfloor_ge : ⌈(1 + e) ^ j⌉₊ ≤ floorH S c := by
        unfold floorH
        exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hmemS, hj_ceil⟩)
      have h1e_pos : 0 < 1 + e := by linarith
      have hlog_pos : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
      by_cases hjJ : j = J
      · have hC_le : (C : ℝ) ≤ (1 + e) ^ J := by
          have h1 : Real.log (C : ℝ) ≤ (J : ℝ) * Real.log (1 + e) :=
            (div_le_iff₀ hlog_pos).1 hJ
          have h2 : (C : ℝ) = Real.exp (Real.log (C : ℝ)) :=
            (Real.exp_log (by exact_mod_cast (by omega : 0 < C))).symm
          rw [h2, ← Real.rpow_natCast, Real.rpow_def_of_pos h1e_pos]
          exact Real.exp_le_exp.2 (by linarith)
        have hc_le : (c : ℝ) ≤ (1 + e) ^ j := by
          rw [hjJ]
          exact le_trans (by exact_mod_cast hcC) hC_le
        have hceil_ge : c ≤ ⌈(1 + e) ^ j⌉₊ := Nat.le_ceil _ |> fun h => by
          exact_mod_cast le_trans hc_le h
        have hfloor_c : (c : ℝ) ≤ (floorH S c : ℝ) := by exact_mod_cast le_trans hceil_ge hfloor_ge
        calc (c : ℝ) / (1 + e) ≤ (c : ℝ) := div_le_self (by positivity) (by linarith)
          _ ≤ (floorH S c : ℝ) := hfloor_c
      · have hj1_le_J : j + 1 ≤ J := by omega
        have hnotA : j + 1 ∉ A := by
          intro hmem
          have := Finset.le_max' A (j + 1) hmem
          omega
        have hc_lt_ceil : c < ⌈(1 + e) ^ (j + 1)⌉₊ := by
          by_contra hle
          push Not at hle
          exact hnotA (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩)
        have hc_lt_pow : (c : ℝ) < (1 + e) ^ (j + 1) := Nat.lt_ceil.1 hc_lt_ceil
        have hpow_le : (1 + e) ^ (j + 1) ≤ (1 + e) * (floorH S c : ℝ) := by
          rw [pow_succ']
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt h1e_pos)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hfloor_ge)
        exact (div_le_iff₀ h1e_pos).2 (by linarith)
  exact ⟨hnodup, hpair, by rw [hH_eq]; exact hHl_eq, hlen_ge, hlen_le, hspaced⟩

/-! ### Part 4: Real & combinatorial asymptotic bounds -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at this

private lemma half_mul_le_log_one_add (e : ℝ) (he0 : 0 < e) (he1 : e ≤ 1) :
    e / 2 ≤ Real.log (1 + e) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + e)
  have h2 : e / 2 ≤ 1 - (1 + e)⁻¹ := by
    have hpos : 0 < 1 + e := by linarith
    rw [show 1 - (1 + e)⁻¹ = e / (1 + e) by field_simp; ring]
    exact div_le_div_of_nonneg_left (le_of_lt he0) hpos (by linarith)
  exact le_trans h2 h1

private lemma choose_mul_pow_le_exp (m k : ℕ) (e : ℝ) (he : 0 < e) :
    (m.choose k : ℝ) * e ^ k ≤ Real.exp (e * m) := by
  have h1 : (m.choose k : ℝ) * e ^ k ≤ (1 + e) ^ m := by
    by_cases hk : k ≤ m
    · rw [add_comm, add_pow]
      have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun i => e ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
        (fun i _ => by positivity) hmem
      simpa [mul_comm] using hsingle
    · have h0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; simp; positivity
  have h2 : (1 + e) ^ m ≤ Real.exp (e * m) := by
    calc (1 + e) ^ m ≤ (Real.exp e) ^ m := by
          gcongr
          linarith [Real.add_one_le_exp e]
      _ = Real.exp ((m : ℝ) * e) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (e * m) := by ring_nf
  exact le_trans h1 h2

private lemma choose_le_exp_bound (m k L : ℕ) (e : ℝ) (he0 : 0 < e) (he1 : e ≤ 1) (hkL : k ≤ L) :
    (m.choose k : ℝ) ≤ Real.exp (e * m + L / e) := by
  have h1 := choose_mul_pow_le_exp m k e he0
  have hpow_pos : 0 < e ^ k := pow_pos he0 k
  have hdiv : (m.choose k : ℝ) ≤ Real.exp (e * m) * (1 / e) ^ k := by
    rw [one_div, inv_pow]
    exact (le_mul_inv_iff₀ hpow_pos).2 h1
  have h1e_ge : 1 ≤ 1 / e := (one_le_div he0).2 he1
  have hpow_le : (1 / e) ^ k ≤ Real.exp (L / e) := by
    calc (1 / e) ^ k ≤ (1 / e) ^ L := pow_le_pow_right₀ h1e_ge hkL
      _ ≤ (Real.exp (1 / e)) ^ L := by
          gcongr
          linarith [Real.add_one_le_exp (1 / e)]
      _ = Real.exp ((L : ℝ) * (1 / e)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (L / e) := by ring_nf
  calc (m.choose k : ℝ) ≤ Real.exp (e * m) * (1 / e) ^ k := hdiv
    _ ≤ Real.exp (e * m) * Real.exp (L / e) := by gcongr
    _ = Real.exp (e * m + L / e) := (Real.exp_add _ _).symm

private lemma real_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private lemma case3_size_cost_bound (n C J L B d ordLen : ℕ) (ε : ℝ)
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hM2 : 2 ≤ n * C) (hord_len : ordLen ≤ n)
    (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hJ_def : J = ⌈Real.log (C : ℝ) / Real.log (1 + ε / 3)⌉₊)
    (hL_ge2 : 2 ≤ L) (hL_le : L ≤ J + 3)
    (hB_def : B = ⌊2 * (L : ℝ) / (ε / 3)⌋₊)
    (hd_def : d = (((J : ℤ) + 1) - ⌊Real.log ((ε / 3) / ((n : ℝ) * (L : ℝ))) / Real.log (1 + ε / 3)⌋).toNat) :
    let C_emit := L * (L + d + 7) + 2 * (n + L + 1) + 2 * (n + n + 1) + 1
    let C_ni := (d + L).choose L * (L + 1 + C_emit)
    let L_ni := (d + L).choose L
    let C_comp := (B + L).choose L * (L + 1 + C_ni)
    let L_comp := (B + L).choose L * L_ni
    let C_a := (J + 1) * (1 + (J + 2 + C_comp))
    let L_a := (J + 1) * L_comp
    let C_pre := 2 + 2 + 1 + 5 + 6 * (J + 3) + 1 + 2 + ordLen * (1 + (ordLen + 2)) + 4 + 8 + 1
    ((1 + 2 ^ L * L_a : ℕ) : ℝ) ≤ 12 * ((n * C : ℕ) : ℝ) ^ (1000 / ε ^ 2) ∧
    ((C_pre + 2 ^ L * (1 + C_a) : ℕ) : ℝ) ≤ 12 * ((n * C : ℕ) : ℝ) ^ (1000 / ε ^ 2) := by
  set M : ℕ := n * C
  set e : ℝ := ε / 3
  have he_pos : 0 < e := by positivity
  have he_lt : e < 1 / 3 := by dsimp [e]; linarith only [hε_lt1]
  have he_le1 : e ≤ 1 := by linarith only [he_lt]
  have hlog1e_pos : 0 < Real.log (1 + e) := Real.log_pos (by linarith only [he_pos])
  have hlog1e_ge : e / 2 ≤ Real.log (1 + e) := half_mul_le_log_one_add e he_pos he_le1
  have hlogM_ge : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) :=
    le_trans half_le_log_two (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge]
  set Y : ℝ := Real.log (M : ℝ) / e
  have hY_ge : (3 / 2 : ℝ) ≤ Y := by
    dsimp [Y]; rw [le_div_iff₀ he_pos]; nlinarith only [hlogM_ge, he_lt, he_pos]
  have hJ_le : (J : ℝ) ≤ 3 * Y := by
    have hC_le_M : (C : ℝ) ≤ M := by exact_mod_cast Nat.le_mul_of_pos_left C hn
    have hdiv : Real.log (C : ℝ) / Real.log (1 + e) ≤ 2 * Y := by
      calc Real.log (C : ℝ) / Real.log (1 + e)
          ≤ Real.log (M : ℝ) / Real.log (1 + e) := by gcongr
        _ ≤ Real.log (M : ℝ) / (e / 2) :=
            div_le_div_of_nonneg_left (le_of_lt hlogM_pos) (by positivity) hlog1e_ge
        _ = 2 * Y := by dsimp [Y]; ring
    have hlt : (J : ℝ) < Real.log (C : ℝ) / Real.log (1 + e) + 1 := by
      rw [hJ_def]
      exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hC)) (le_of_lt hlog1e_pos))
    linarith only [hdiv, hlt, hY_ge]
  have hL_leR : (L : ℝ) ≤ 5 * Y := by
    have hL3 : (L : ℝ) ≤ (J : ℝ) + 3 := by exact_mod_cast hL_le
    linarith only [hL3, hJ_le, hY_ge]
  have hB_leR : (B : ℝ) ≤ 2 * (L : ℝ) / e := by
    rw [hB_def]; exact Nat.floor_le (by positivity)
  set lo : ℤ := ⌊Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e)⌋
  set hi : ℤ := (J : ℤ) + 1
  have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL_ge2
    nlinarith only [hn1, hL2]
  have hlo_le0 : lo ≤ 0 := by
    refine Int.floor_le_iff.2 ?_
    have hdiv_lt : e / ((n : ℝ) * (L : ℝ)) < 1 :=
      (div_lt_one (by linarith only [hnL_ge2])).2 (by linarith only [he_lt, hnL_ge2])
    have hlog_neg : Real.log (e / ((n : ℝ) * (L : ℝ))) < 0 :=
      Real.log_neg (div_pos he_pos (by linarith only [hnL_ge2])) hdiv_lt
    have hq : Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e) < 0 :=
      div_neg_of_neg_of_pos hlog_neg hlog1e_pos
    norm_num; linarith only [hq]
  have hd_cast : (d : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have h1 : (d : ℤ) = hi - lo := by
      rw [hd_def]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast h1
  set X : ℝ := Real.log (M : ℝ) / e ^ 2
  have hX_eq : X = Y / e := by dsimp [X, Y]; ring
  have hY_le_X : Y ≤ X := by
    rw [hX_eq, le_div_iff₀ he_pos]; nlinarith only [hY_ge, he_lt]
  have hX_ge : (9 / 2 : ℝ) ≤ X := by
    dsimp [X]; rw [le_div_iff₀ (pow_pos he_pos 2)]; nlinarith only [hlogM_ge, he_lt, he_pos]
  have hX_pos : 0 < X := by linarith only [hX_ge]
  have hlogM_le_X : Real.log (M : ℝ) ≤ X := by
    have he2 : e ^ 2 ≤ 1 := by nlinarith only [he_lt, he_pos]
    dsimp [X]; rw [le_div_iff₀ (pow_pos he_pos 2)]; nlinarith only [he2, hlogM_pos]
  have hd_leR : (d : ℝ) ≤ 25 * X := by
    rw [hd_cast]
    have hhiR : (hi : ℝ) = (J : ℝ) + 1 := by simp [hi]
    have hlo_gt : Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e) - 1 < (lo : ℝ) :=
      Int.sub_one_lt_floor _
    have hneg_log : -Real.log (e / ((n : ℝ) * (L : ℝ))) = Real.log (((n : ℝ) * (L : ℝ)) / e) := by
      rw [← Real.log_inv, inv_div]
    have hlog_nLe : Real.log (((n : ℝ) * (L : ℝ)) / e) ≤ 10 * Y := by
      have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_mul_of_pos_right n hC
      have hlogM_le_M : Real.log (M : ℝ) ≤ M := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M)
        linarith only [h]
      have hL_le_M : (L : ℝ) ≤ 5 * (M : ℝ) / e := by
        calc (L : ℝ) ≤ 5 * (Real.log (M : ℝ) / e) := hL_leR
          _ ≤ 5 * ((M : ℝ) / e) := by gcongr
          _ = 5 * (M : ℝ) / e := by ring
      have hprod : ((n : ℝ) * (L : ℝ)) / e ≤ 5 * (M : ℝ) ^ 2 / e ^ 2 := by
        calc ((n : ℝ) * (L : ℝ)) / e ≤ ((M : ℝ) * (5 * (M : ℝ) / e)) / e := by gcongr
          _ = 5 * (M : ℝ) ^ 2 / e ^ 2 := by ring
      have hlog1 : Real.log (((n : ℝ) * (L : ℝ)) / e) ≤ Real.log (5 * (M : ℝ) ^ 2 / e ^ 2) :=
        Real.log_le_log (by positivity) hprod
      have hlog2 : Real.log (5 * (M : ℝ) ^ 2 / e ^ 2) =
          Real.log 5 + 2 * Real.log (M : ℝ) + 2 * Real.log (1 / e) := by
        rw [show (5 * (M : ℝ) ^ 2 / e ^ 2) = 5 * (M : ℝ) ^ 2 * (1 / e) ^ 2 by ring]
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]
        ring
      have hlog5 : Real.log 5 ≤ 4 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
        linarith only [h]
      have hlog1e : Real.log (1 / e) ≤ 1 / e := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / e)
        linarith only [h]
      have h10 : 10 * Real.log (M : ℝ) ≤ 6 * Y := by
        dsimp [Y]; rw [show 6 * (Real.log (M : ℝ) / e) = 6 * Real.log (M : ℝ) / e by ring,
          le_div_iff₀ he_pos]; nlinarith only [he_lt, hlogM_pos]
      have h2e : 2 / e ≤ 4 * Y := by
        dsimp [Y]; rw [show 4 * (Real.log (M : ℝ) / e) = 4 * Real.log (M : ℝ) / e by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hlogM_ge]) (le_of_lt he_pos)
      have hmul2 : 2 * (1 / e) = 2 / e := by ring
      linarith only [hlog1, hlog2, hlog5, hlog1e, h10, h2e, hmul2, hlogM_ge]
    have hneg_lo : -(lo : ℝ) ≤ 20 * X + 1 := by
      have h1 : -(lo : ℝ) ≤ Real.log (((n : ℝ) * (L : ℝ)) / e) / Real.log (1 + e) + 1 := by
        have : -(Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e)) =
            Real.log (((n : ℝ) * (L : ℝ)) / e) / Real.log (1 + e) := by
          rw [← neg_div, hneg_log]
        linarith only [hlo_gt, this]
      have h2 : Real.log (((n : ℝ) * (L : ℝ)) / e) / Real.log (1 + e) ≤ (10 * Y) / (e / 2) := by
        calc Real.log (((n : ℝ) * (L : ℝ)) / e) / Real.log (1 + e)
            ≤ (10 * Y) / Real.log (1 + e) := by gcongr
          _ ≤ (10 * Y) / (e / 2) :=
              div_le_div_of_nonneg_left (by linarith only [hY_ge]) (by positivity) hlog1e_ge
      have h3 : (10 * Y) / (e / 2) = 20 * X := by rw [hX_eq]; ring
      linarith only [h1, h2, h3]
    linarith only [hhiR, hneg_lo, hJ_le, hY_le_X, hX_ge]
  have h_chooseB : ((B + L).choose L : ℝ) ≤ Real.exp (10 * X) := by
    refine le_trans (choose_le_exp_bound (B + L) L L e he_pos he_le1 le_rfl) ?_
    apply Real.exp_le_exp.2
    push_cast
    have heB : e * (B : ℝ) ≤ 2 * (L : ℝ) := by
      calc e * (B : ℝ) ≤ e * (2 * (L : ℝ) / e) := by gcongr
        _ = 2 * (L : ℝ) := by field_simp
    have h3L : 3 * (L : ℝ) ≤ 5 * X := by
      have h1 : 3 * (L : ℝ) ≤ 15 * Y := by linarith only [hL_leR]
      have h2 : 15 * Y ≤ 5 * X := by
        rw [hX_eq, show 5 * (Y / e) = 5 * Y / e by ring, le_div_iff₀ he_pos]
        nlinarith only [he_lt, hY_ge]
      linarith only [h1, h2]
    have hLe : (L : ℝ) / e ≤ 5 * X := by
      calc (L : ℝ) / e ≤ (5 * Y) / e := by gcongr
        _ = 5 * X := by rw [hX_eq]; ring
    have heL_le : e * (L : ℝ) ≤ (L : ℝ) := by
      have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith only [he_le1, hLnn]
    linarith only [heB, h3L, hLe, heL_le]
  have h_chooseD : ((d + L).choose L : ℝ) ≤ Real.exp (15 * X) := by
    refine le_trans (choose_le_exp_bound (d + L) L L e he_pos he_le1 le_rfl) ?_
    apply Real.exp_le_exp.2
    push_cast
    have hed : e * (d : ℝ) ≤ 9 * X := by
      calc e * (d : ℝ) ≤ e * (25 * X) := by gcongr
        _ ≤ 9 * X := by nlinarith only [he_lt, hX_pos]
    have heL : e * (L : ℝ) ≤ X := by
      have h5 : e * (L : ℝ) ≤ 5 * Real.log (M : ℝ) := by
        calc e * (L : ℝ) ≤ e * (5 * Y) := by gcongr
          _ = 5 * Real.log (M : ℝ) := by dsimp [Y]; field_simp
      have he2 : 5 * e ^ 2 ≤ 1 := by nlinarith only [he_lt, he_pos]
      have h5X : 5 * Real.log (M : ℝ) ≤ X := by
        dsimp [X]; rw [le_div_iff₀ (pow_pos he_pos 2)]; nlinarith only [he2, hlogM_pos]
      linarith only [h5, h5X]
    have hLe : (L : ℝ) / e ≤ 5 * X := by
      calc (L : ℝ) / e ≤ (5 * Y) / e := by gcongr
        _ = 5 * X := by rw [hX_eq]; ring
    linarith only [hed, heL, hLe]
  have hL_le5X : (L : ℝ) ≤ 5 * X := by linarith only [hL_leR, hY_le_X]
  have h_2powL : ((2 ^ L : ℕ) : ℝ) ≤ Real.exp (5 * X) := by
    push_cast
    calc (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := by
          gcongr; linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (5 * X) := Real.exp_le_exp.2 hL_le5X
  have h_J1 : ((J + 1 : ℕ) : ℝ) ≤ Real.exp (4 * X) := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 4 * X := by push_cast; linarith only [hJ_le, hY_le_X, hX_ge]
    exact le_trans h1 (real_le_exp _)
  have h210_le : (210 : ℝ) ≤ Real.exp (6 * X) := by
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h210 : (210 : ℝ) ≤ Real.exp 6 := by
      calc (210 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := by gcongr
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    exact le_trans h210 (Real.exp_le_exp.2 (by linarith only [hX_ge]))
  have h_exp_to_rpow : Real.exp (100 * X) ≤ ((n * C : ℕ) : ℝ) ^ (1000 / ε ^ 2) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n * C))]
    apply Real.exp_le_exp.2
    have h1 : 100 * X = 900 * (Real.log (M : ℝ) / ε ^ 2) := by dsimp [X, e]; ring
    rw [h1]
    have h2 : Real.log ((n * C : ℕ) : ℝ) * (1000 / ε ^ 2) = 1000 * (Real.log (M : ℝ) / ε ^ 2) := by
      dsimp [M]; ring
    rw [h2]
    have hq : 0 ≤ Real.log (M : ℝ) / ε ^ 2 := by positivity
    linarith only [hq]
  intro C_emit C_ni L_ni C_comp L_comp C_a L_a C_pre
  have h_Cemit : ((L + 1 + C_emit : ℕ) : ℝ) ≤ Real.exp (20 * X) := by
    have hn_leM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_mul_of_pos_right n hC
    have hM_eq : (M : ℝ) = Real.exp (Real.log (M : ℝ)) :=
      (Real.exp_log (by exact_mod_cast (by omega : 0 < M))).symm
    have hX_exp : X ≤ Real.exp X := real_le_exp X
    have hpoly : ((L + 1 + C_emit : ℕ) : ℝ) ≤ 200 * X ^ 2 + 10 * (M : ℝ) := by
      have h1 : ((L + 1 + C_emit : ℕ) : ℝ) =
          (L : ℝ) + 1 + ((L : ℝ) * ((L : ℝ) + (d : ℝ) + 7) +
            2 * ((n : ℝ) + (L : ℝ) + 1) + 2 * ((n : ℝ) + (n : ℝ) + 1) + 1) := by
        dsimp [C_emit]; push_cast; ring
      rw [h1]
      have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hsq : (1 : ℝ) ≤ X ^ 2 := by nlinarith only [hX_ge]
      have hX2 : 2 * X ≤ X ^ 2 := by nlinarith only [hX_ge]
      have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hLd : (L : ℝ) * ((L : ℝ) + (d : ℝ)) ≤ 150 * X ^ 2 := by
        nlinarith only [hL_le5X, hd_leR, hLnn, hdnn, hX_pos]
      have hLd7 : (L : ℝ) * ((L : ℝ) + (d : ℝ) + 7) = (L : ℝ) * ((L : ℝ) + (d : ℝ)) + 7 * (L : ℝ) := by ring
      linarith only [hLd7, hLd, hL_le5X, hn_leM, hsq, hX2, hMnn]
    calc ((L + 1 + C_emit : ℕ) : ℝ) ≤ 200 * X ^ 2 + 10 * (M : ℝ) := hpoly
      _ ≤ 200 * (Real.exp X) ^ 2 + 10 * Real.exp (Real.log (M : ℝ)) := by
          rw [← hM_eq]; gcongr
      _ = 200 * Real.exp (2 * X) + 10 * Real.exp (Real.log (M : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 200 * Real.exp (2 * X) + 10 * Real.exp (2 * X) := by
          gcongr; linarith only [hlogM_le_X, hX_pos]
      _ = 210 * Real.exp (2 * X) := by ring
      _ ≤ Real.exp (6 * X) * Real.exp (2 * X) := by gcongr
      _ = Real.exp (8 * X) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (20 * X) := Real.exp_le_exp.2 (by linarith only [hX_pos])
  have h_Cpre : (C_pre : ℝ) ≤ Real.exp (20 * X) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_mul_of_pos_right n hC
    have hM_eq : (M : ℝ) = Real.exp (Real.log (M : ℝ)) :=
      (Real.exp_log (by exact_mod_cast (by omega : 0 < M))).symm
    have hordR : (ordLen : ℝ) ≤ M := le_trans (by exact_mod_cast hord_len) hnM
    have hpoly : (C_pre : ℝ) ≤ 50 * X + 10 * (M : ℝ) ^ 2 := by
      have h1 : (C_pre : ℝ) =
          2 + 2 + 1 + 5 + 6 * ((J : ℝ) + 3) + 1 + 2 +
            (ordLen : ℝ) * (1 + ((ordLen : ℝ) + 2)) + 4 + 8 + 1 := by
        dsimp [C_pre]; push_cast; ring
      rw [h1]
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have hordnn : (0 : ℝ) ≤ ordLen := Nat.cast_nonneg ordLen
      nlinarith only [hJ_le, hY_le_X, hX_ge, hordR, hM1, hordnn]
    calc (C_pre : ℝ) ≤ 50 * X + 10 * (M : ℝ) ^ 2 := hpoly
      _ ≤ 50 * Real.exp X + 10 * (Real.exp (Real.log (M : ℝ))) ^ 2 := by
          rw [← hM_eq]; gcongr; exact real_le_exp X
      _ = 50 * Real.exp X + 10 * Real.exp (2 * Real.log (M : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 50 * Real.exp (2 * X) + 10 * Real.exp (2 * X) := by
          gcongr <;> linarith only [hlogM_le_X, hX_pos]
      _ = 60 * Real.exp (2 * X) := by ring
      _ ≤ 210 * Real.exp (2 * X) := by gcongr; norm_num
      _ ≤ Real.exp (6 * X) * Real.exp (2 * X) := by gcongr
      _ = Real.exp (8 * X) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (20 * X) := Real.exp_le_exp.2 (by linarith only [hX_pos])
  constructor
  · have h1 : ((1 + 2 ^ L * L_a : ℕ) : ℝ) = 1 + ((2 ^ L : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) *
        (((B + L).choose L : ℝ) * ((d + L).choose L : ℝ))) := by
      dsimp [L_a, L_comp, L_ni]; push_cast; ring
    rw [h1]
    have h2 : ((2 ^ L : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) *
        (((B + L).choose L : ℝ) * ((d + L).choose L : ℝ))) ≤ Real.exp (34 * X) := by
      calc _ ≤ Real.exp (5 * X) * (Real.exp (4 * X) * (Real.exp (10 * X) * Real.exp (15 * X))) := by gcongr
        _ = Real.exp (34 * X) := by simp only [← Real.exp_add]; ring_nf
    have h3 : (1 : ℝ) ≤ Real.exp (34 * X) := Real.one_le_exp (by linarith only [hX_pos])
    have h4 : Real.exp (34 * X) ≤ Real.exp (100 * X) := Real.exp_le_exp.2 (by linarith only [hX_pos])
    linarith only [h2, h3, h4, h_exp_to_rpow]
  · have hCni : (C_ni : ℝ) ≤ Real.exp (35 * X) := by
      have h1 : (C_ni : ℝ) = ((d + L).choose L : ℝ) * ((L + 1 + C_emit : ℕ) : ℝ) := by
        dsimp [C_ni]; push_cast; ring
      rw [h1]
      calc _ ≤ Real.exp (15 * X) * Real.exp (20 * X) := by gcongr
        _ = Real.exp (35 * X) := by rw [← Real.exp_add]; ring_nf
    have h2le : (2 : ℝ) ≤ Real.exp (2 * X) :=
      le_trans (by linarith only [hX_ge] : (2 : ℝ) ≤ 2 * X) (real_le_exp _)
    have hCcomp : (C_comp : ℝ) ≤ Real.exp (47 * X) := by
      have h1 : (C_comp : ℝ) = ((B + L).choose L : ℝ) * ((L : ℝ) + 1 + (C_ni : ℝ)) := by
        dsimp [C_comp]; push_cast; ring
      rw [h1]
      have hL1 : (L : ℝ) + 1 ≤ Real.exp (35 * X) :=
        le_trans (by linarith only [hL_le5X, hX_ge] : (L : ℝ) + 1 ≤ 35 * X) (real_le_exp _)
      have hsum : (L : ℝ) + 1 + (C_ni : ℝ) ≤ 2 * Real.exp (35 * X) := by linarith only [hL1, hCni]
      calc ((B + L).choose L : ℝ) * ((L : ℝ) + 1 + (C_ni : ℝ))
          ≤ Real.exp (10 * X) * (2 * Real.exp (35 * X)) := by gcongr
        _ ≤ Real.exp (10 * X) * (Real.exp (2 * X) * Real.exp (35 * X)) := by gcongr
        _ = Real.exp (47 * X) := by simp only [← Real.exp_add]; ring_nf
    have hCa : (1 : ℝ) + (C_a : ℝ) ≤ Real.exp (55 * X) := by
      have h1 : (C_a : ℝ) = ((J + 1 : ℕ) : ℝ) * (1 + ((J : ℝ) + 2 + (C_comp : ℝ))) := by
        dsimp [C_a]; push_cast; ring
      have hJ3 : 1 + ((J : ℝ) + 2) ≤ Real.exp (47 * X) :=
        le_trans (by linarith only [hJ_le, hY_le_X, hX_ge] : 1 + ((J : ℝ) + 2) ≤ 47 * X) (real_le_exp _)
      have hsum : 1 + ((J : ℝ) + 2 + (C_comp : ℝ)) ≤ 2 * Real.exp (47 * X) := by linarith only [hJ3, hCcomp]
      have hCa_le : (C_a : ℝ) ≤ Real.exp (53 * X) := by
        rw [h1]
        calc ((J + 1 : ℕ) : ℝ) * (1 + ((J : ℝ) + 2 + (C_comp : ℝ)))
            ≤ Real.exp (4 * X) * (2 * Real.exp (47 * X)) := by gcongr
          _ ≤ Real.exp (4 * X) * (Real.exp (2 * X) * Real.exp (47 * X)) := by gcongr
          _ = Real.exp (53 * X) := by simp only [← Real.exp_add]; ring_nf
      have h1le : (1 : ℝ) ≤ Real.exp (53 * X) := Real.one_le_exp (by linarith only [hX_pos])
      calc (1 : ℝ) + (C_a : ℝ) ≤ 2 * Real.exp (53 * X) := by linarith only [h1le, hCa_le]
        _ ≤ Real.exp (2 * X) * Real.exp (53 * X) := by gcongr
        _ = Real.exp (55 * X) := by rw [← Real.exp_add]; ring_nf
    have hcostR : ((C_pre + 2 ^ L * (1 + C_a) : ℕ) : ℝ) =
        (C_pre : ℝ) + ((2 ^ L : ℕ) : ℝ) * (1 + (C_a : ℝ)) := by push_cast; ring
    rw [hcostR]
    have hprod : ((2 ^ L : ℕ) : ℝ) * (1 + (C_a : ℝ)) ≤ Real.exp (60 * X) := by
      calc _ ≤ Real.exp (5 * X) * Real.exp (55 * X) := by gcongr
        _ = Real.exp (60 * X) := by rw [← Real.exp_add]; ring_nf
    have hpre : (C_pre : ℝ) ≤ Real.exp (60 * X) :=
      le_trans h_Cpre (Real.exp_le_exp.2 (by linarith only [hX_pos]))
    have h60 : Real.exp (60 * X) ≤ Real.exp (100 * X) := Real.exp_le_exp.2 (by linarith only [hX_pos])
    linarith only [hprod, hpre, h60, h_exp_to_rpow]

/-! ### Part 5: Main Case 3 universality helper -/

private lemma lamList_sublist_levelList {n : ℕ} (wts : Weights n) (r : Fin n → ℝ)
    (pM : ℕ →₀ ℝ) (I : Finset (Fin n)) (Ustep : Fin n → ℕ) (e : ℝ) (C J : ℕ) (he : 0 < e)
    (hC : 1 ≤ C) (hJ : Real.log C / Real.log (1 + e) ≤ J) :
    (lamList wts r pM I (levelList e C J).toFinset Ustep e).Sublist (levelList e C J) := by
  have hprops := levelList_props e he C J hC hJ
  set H := (levelList e C J).toFinset
  have hHl : levelList e C J = (H.sort (· ≤ ·)).reverse := hprops.2.2.1
  rw [lamList]
  conv_rhs => rw [hHl]
  refine List.reverse_sublist.2 ?_
  have hsub : Lam wts r pM I H Ustep e ⊆ H := Finset.filter_subset _ _
  have hnd1 := Finset.sort_nodup (Lam wts r pM I H Ustep e) (· ≤ ·)
  have hp1 := Finset.pairwise_sort (Lam wts r pM I H Ustep e) (· ≤ ·)
  have hnd2 := Finset.sort_nodup H (· ≤ ·)
  have hp2 := Finset.pairwise_sort H (· ≤ ·)
  have hlt1 : ((Lam wts r pM I H Ustep e).sort (· ≤ ·)).Pairwise (· < ·) :=
    (List.pairwise_and_iff.2 ⟨hp1, hnd1⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlt2 : (H.sort (· ≤ ·)).Pairwise (· < ·) :=
    (List.pairwise_and_iff.2 ⟨hp2, hnd2⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hmem : ∀ x ∈ (Lam wts r pM I H Ustep e).sort (· ≤ ·), x ∈ H.sort (· ≤ ·) := by
    intro x hx; rw [Finset.mem_sort] at hx ⊢; exact hsub hx
  suffices ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂ from this _ _ hlt1 hlt2 hmem
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil => intro _ _ _; exact List.nil_sublist _
  | cons a t ih =>
      intro hp₁ hp₂ hm
      induction l₂ with
      | nil => exact absurd (hm a List.mem_cons_self) (by simp)
      | cons b s ihs =>
          rcases List.pairwise_cons.1 hp₁ with ⟨ha, ht⟩
          rcases List.pairwise_cons.1 hp₂ with ⟨hb, hs⟩
          have ha_mem := hm a List.mem_cons_self
          rcases List.mem_cons.1 ha_mem with heq | has
          · subst heq
            refine List.Sublist.cons_cons a (ih s ht hs fun x hx => ?_)
            have hxm := hm x (List.mem_cons_of_mem a hx)
            rcases List.mem_cons.1 hxm with rfl | hxs
            · exact absurd (ha x hx) (lt_irrefl _)
            · exact hxs
          · refine List.Sublist.cons b (ihs hs fun x hx => ?_)
            have hxm := hm x hx
            rcases List.mem_cons.1 hxm with hxb | hxs
            · subst hxb
              rcases List.mem_cons.1 hx with hba | hbt
              · subst hba; exact absurd (hb x has) (lt_irrefl _)
              · have := ha x hbt
                have := hb a has
                omega
            · exact hxs

private lemma universal_zero_of_rev_zero {n : ℕ} (wts : Weights n) (hw : wts.Pos)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (pM : ℕ →₀ ℝ) (hM : IsLaw pM)
    (I : Finset (Fin n)) (ε : ℝ) (U : Fin n → ℕ)
    (hzero : (1 - ε) * ∑ i ∈ I, r i * expX wts pM U i ≤ 0) :
    (∀ i, i ∉ I → expX wts pM U i ≤ expX wts pM (swap I U 0) i) ∧
    (1 - ε) * ∑ i ∈ I, r i * expX wts pM U i ≤ ∑ i ∈ I, r i * expX wts pM (swap I U 0) i ∧
    norm1 (swap I U 0) ≤ norm1 U := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine expX_le_of_le_eq wts hw pM hM U (swap I U 0) ?_ i ?_
    · intro j; simp only [swap]; split_ifs <;> simp
    · simp [swap, hi]
  · refine le_trans hzero ?_
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (expX_nonneg wts pM hM _ i)
  · unfold norm1
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [swap]; split_ifs <;> simp

private lemma case3_universal {n C : ℕ} (hn : 1 ≤ n) (hC : 1 ≤ C)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (I : Finset (Fin n)) (ord : List (Fin n))
    (hord : IsPriceOrder r I ord) (hord_ne : ord ≠ []) (ε : ℝ) (hε : 0 < ε) (hε_lt1 : ε < 1)
    (acc : List (Fin n → ℕ))
    (h0mem : (0 : Fin n → ℕ) ∈ acc)
    (hcand :
      let e := ε / 3
      let J := ⌈Real.log (C : ℝ) / Real.log (1 + e)⌉₊
      let Hl := levelList e C J
      let L := Hl.length
      let r1 := (ord.head?.map r).getD 0
      let rs := ord.map r
      let B := ⌊2 * (L : ℝ) / e⌋₊
      let lo := ⌊Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e)⌋
      let hi := (J : ℤ) + 1
      ∀ (Λ : List ℕ), Λ.Sublist Hl →
        ∀ (a : ℕ), a ≤ J →
        ∀ (μ : List ℕ), μ.length = Λ.length → μ.sum ≤ B →
        ∀ (ν : List ℤ), ν.length = Λ.length → (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) → ν.Pairwise (· ≥ ·) →
        ∀ (ks : List ℕ),
          greedyLengths rs ((μ.zip ν).map fun p =>
            (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks →
          stepVec ord Λ ks ∈ acc) :
    ∀ wts : Weights n, wts.Pos → wts.UniformOn I → ∀ pM : ℕ →₀ ℝ, IsLaw pM →
      IsUniversal wts r pM C ε I acc := by
  set e : ℝ := ε / 3
  have he_pos : 0 < e := by positivity
  have he_lt : e < 1 / 3 := by dsimp [e]; linarith
  have h1e_pos : 0 < 1 + e := by linarith
  have hlog1e_pos : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
  set J : ℕ := ⌈Real.log (C : ℝ) / Real.log (1 + e)⌉₊
  set Hl : List ℕ := levelList e C J
  set H : Finset ℕ := Hl.toFinset
  set L : ℕ := Hl.length
  set r1 : ℝ := (ord.head?.map r).getD 0
  set rs : List ℝ := ord.map r
  set B : ℕ := ⌊2 * (L : ℝ) / e⌋₊
  set lo : ℤ := ⌊Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e)⌋
  set hi : ℤ := (J : ℤ) + 1
  have hHl_props := levelList_props e he_pos C J hC (Nat.le_ceil _)
  have hL_ge2 : 2 ≤ L := hHl_props.2.2.2.1
  have hH_spaced : IsSpaced e C H := hHl_props.2.2.2.2.2
  have hH_card : H.card = L := List.toFinset_card_of_nodup hHl_props.1
  have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL_ge2
    nlinarith
  intro wts hw hI pM hM U hU
  obtain ⟨Vup, hVup_mono, hVup_off, hVup_rev, hVup_norm⟩ :=
    lemma_6 wts hw r hr pM hM I hI ord hord U
  set Uup : Fin n → ℕ := swap I U Vup
  have hUup_off : ∀ i, i ∉ I → Uup i = U i := fun i hi => by simp [Uup, swap, hi]
  obtain ⟨hUstep_off_exp, hUstep_rev, hUstep_norm⟩ :=
    lemma_7 wts hw r hr pM hM I hI C U hU Uup hUup_off hVup_off hVup_rev hVup_norm e he_pos H hH_spaced
  set Ustep : Fin n → ℕ := swap I U fun i => floorH H (Uup i)
  have hUstep_off : ∀ i, i ∉ I → Ustep i = U i := fun i hi => by simp [Ustep, swap, hi]
  have hUstep_val : ∀ i ∈ I, Ustep i ∈ H := by
    intro i hi
    simp only [Ustep, swap, if_pos hi, floorH]
    have hne : (H.filter (· ≤ Uup i)).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨hH_spaced.1, Nat.zero_le _⟩⟩
    have hsup_eq : (H.filter (· ≤ Uup i)).sup id = (H.filter (· ≤ Uup i)).max' hne := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun b hb => Finset.le_max' _ b hb
      · exact Finset.le_sup (f := id) (Finset.max'_mem _ hne)
    rw [hsup_eq]
    exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1
  have hUstep_mono : NonincAlong ord Ustep := by
    unfold NonincAlong
    have hUup_mono : ord.Pairwise fun i j => Uup j ≤ Uup i := by
      refine hVup_mono.imp_of_mem fun {i j} hi hj hle => ?_
      have hiI : i ∈ I := (hord.2.1 i).1 hi
      have hjI : j ∈ I := (hord.2.1 j).1 hj
      simpa [Uup, swap, hiI, hjI] using hle
    refine hUup_mono.imp_of_mem fun {i j} hi hj hle => ?_
    have hiI : i ∈ I := (hord.2.1 i).1 hi
    have hjI : j ∈ I := (hord.2.1 j).1 hj
    simp only [Ustep, swap, if_pos hiI, if_pos hjI, floorH]
    exact Finset.sup_mono fun x hx =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, le_trans (Finset.mem_filter.1 hx).2 hle⟩
  by_cases hpos : ∃ h ∈ H, 0 < Rlev wts r pM I Ustep h
  · cases hord_eq : ord with
    | nil => exact absurd hord_eq hord_ne
    | cons i₁ tail =>
      have hi₁_ord : i₁ ∈ ord := by rw [hord_eq]; exact List.mem_cons_self
      have hi₁_I : i₁ ∈ I := (hord.2.1 i₁).1 hi₁_ord
      have hr1_eq : r1 = r i₁ := by simp [r1, hord_eq]
      have hr_le_i₁ : ∀ j ∈ I, r j ≤ r i₁ := by
        intro j hj
        have hj_ord : j ∈ ord := (hord.2.1 j).2 hj
        rw [hord_eq] at hj_ord
        rcases List.mem_cons.1 hj_ord with rfl | hj_tail
        · exact le_rfl
        · have hp := hord.2.2; rw [hord_eq] at hp
          exact (List.pairwise_cons.1 hp).1 j hj_tail
      have hU_le_i₁ : ∀ j ∈ I, Ustep j ≤ Ustep i₁ := by
        intro j hj
        have hj_ord : j ∈ ord := (hord.2.1 j).2 hj
        rw [hord_eq] at hj_ord
        rcases List.mem_cons.1 hj_ord with rfl | hj_tail
        · exact le_rfl
        · have hp := hUstep_mono; rw [hord_eq] at hp
          exact (List.pairwise_cons.1 hp).1 j hj_tail
      rcases hpos with ⟨h_ex, hh_ex_H, hh_ex_pos⟩
      have hpos' : ∃ h ∈ H, 0 < Rlev wts r pM I Ustep h := ⟨h_ex, hh_ex_H, hh_ex_pos⟩
      have hex_j : ∃ j ∈ I, 0 < r j ∧ 0 < expX wts pM Ustep j := by
        by_contra hall
        push Not at hall
        have h0 : Rlev wts r pM I Ustep h_ex = 0 := by
          unfold Rlev
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjI : j ∈ I := (Finset.mem_filter.1 hj).1
          by_cases hrj : r j = 0
          · simp [hrj]
          · have hrj_pos : 0 < r j := lt_of_le_of_ne (hr j) (Ne.symm hrj)
            have hex0 : expX wts pM Ustep j = 0 :=
              le_antisymm (hall j hjI hrj_pos) (expX_nonneg wts pM hM Ustep j)
            simp [hex0]
        linarith
      rcases hex_j with ⟨j₀, hj₀I, hrj₀_pos, hexj₀_pos⟩
      have hr1_pos : 0 < r i₁ := lt_of_lt_of_le hrj₀_pos (hr_le_i₁ j₀ hj₀I)
      have hUj₀_pos : 0 < Ustep j₀ := by
        by_contra h0
        have h0' : Ustep j₀ = 0 := Nat.eq_zero_of_not_pos h0
        have : expX wts pM Ustep j₀ = 0 := by rw [expX_eq_sum_unitProb, h0']; simp
        linarith
      have hUi₁_pos : 0 < Ustep i₁ := lt_of_lt_of_le hUj₀_pos (hU_le_i₁ j₀ hj₀I)
      set φ : ℝ := unitProb wts pM Ustep i₁ 1
      have hφ_pos : 0 < φ :=
        unitProb_one_pos wts hw pM hM Ustep i₁ hUi₁_pos ⟨j₀, hexj₀_pos⟩
      have hφ_le_exp : φ ≤ expX wts pM Ustep i₁ :=
        unitProb_one_le_expX wts pM hM Ustep i₁ hUi₁_pos
      have hR_i₁_pos : 0 < Rlev wts r pM I Ustep (Ustep i₁) := by
        unfold Rlev
        have hmem : i₁ ∈ lev I Ustep (Ustep i₁) := Finset.mem_filter.2 ⟨hi₁_I, rfl⟩
        have hle := Finset.single_le_sum
          (f := fun j => r j * expX wts pM Ustep j)
          (fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j)) hmem
        exact lt_of_lt_of_le (mul_pos hr1_pos (lt_of_lt_of_le hφ_pos hφ_le_exp)) hle
      have hhMin_eq : hMin wts r pM I H Ustep = Ustep i₁ := by
        unfold hMin
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun h hh => ?_
          have hhpos : 0 < Rlev wts r pM I Ustep h := (Finset.mem_filter.1 hh).2
          have hne : (lev I Ustep h).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [Rlev, hemp] at hhpos
          rcases hne with ⟨j, hj⟩
          have hjI := (Finset.mem_filter.1 hj).1
          have hjh := (Finset.mem_filter.1 hj).2
          simpa [← hjh] using hU_le_i₁ j hjI
        · exact Finset.le_sup (f := id)
            (Finset.mem_filter.2 ⟨hUstep_val i₁ hi₁_I, hR_i₁_pos⟩)
      have hi₁_lev : i₁ ∈ lev I Ustep (hMin wts r pM I H Ustep) := by
        rw [hhMin_eq]; exact Finset.mem_filter.2 ⟨hi₁_I, rfl⟩
      have hi₁_maxr : ∀ j ∈ lev I Ustep (hMin wts r pM I H Ustep), r j ≤ r i₁ :=
        fun j hj => hr_le_i₁ j (Finset.mem_filter.1 hj).1
      set S : ℝ := ∑ h ∈ Lam wts r pM I H Ustep e, Rlev wts r pM I Ustep h
      have hhMin_mem_Lam : hMin wts r pM I H Ustep ∈ Lam wts r pM I H Ustep e := by
        unfold Lam
        refine Finset.mem_filter.2 ⟨hhMin_eq ▸ hUstep_val i₁ hi₁_I, ?_⟩
        have hcoef : e / (H.card : ℝ) ≤ 1 := by
          rw [hH_card]
          exact (div_le_one (by exact_mod_cast (by omega : 0 < L))).2 (by
            have : (2 : ℝ) ≤ L := by exact_mod_cast hL_ge2
            linarith)
        exact mul_le_of_le_one_left (le_of_lt (hhMin_eq ▸ hR_i₁_pos)) hcoef
      have hS_lower : φ * r i₁ ≤ S := by
        have h1 : r i₁ * φ ≤ Rlev wts r pM I Ustep (Ustep i₁) := by
          unfold Rlev
          have hmem : i₁ ∈ lev I Ustep (Ustep i₁) := Finset.mem_filter.2 ⟨hi₁_I, rfl⟩
          have hle := Finset.single_le_sum
            (f := fun j => r j * expX wts pM Ustep j)
            (fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j)) hmem
          exact le_trans (mul_le_mul_of_nonneg_left hφ_le_exp (hr i₁)) hle
        have h2 : Rlev wts r pM I Ustep (hMin wts r pM I H Ustep) ≤ S :=
          Finset.single_le_sum
            (fun h _ => Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j))
            hhMin_mem_Lam
        rw [hhMin_eq] at h2
        linarith
      have hS_upper : S ≤ (C : ℝ) * φ * r i₁ := by
        have hdisj : Set.PairwiseDisjoint (Lam wts r pM I H Ustep e : Set ℕ) (lev I Ustep) := by
          intro h₁ _ h₂ _ hne
          refine Finset.disjoint_left.2 fun j hj₁ hj₂ => ?_
          exact hne ((Finset.mem_filter.1 hj₁).2.symm.trans (Finset.mem_filter.1 hj₂).2)
        have hsum_eq : S = ∑ j ∈ (Lam wts r pM I H Ustep e).biUnion (lev I Ustep),
            r j * expX wts pM Ustep j := (Finset.sum_biUnion hdisj).symm
        rw [hsum_eq]
        have hsubI : (Lam wts r pM I H Ustep e).biUnion (lev I Ustep) ⊆ I := by
          intro j hj
          rcases Finset.mem_biUnion.1 hj with ⟨_, _, hj'⟩
          exact (Finset.mem_filter.1 hj').1
        calc ∑ j ∈ (Lam wts r pM I H Ustep e).biUnion (lev I Ustep), r j * expX wts pM Ustep j
            ≤ ∑ j ∈ (Lam wts r pM I H Ustep e).biUnion (lev I Ustep),
                r i₁ * ((Ustep j : ℝ) * φ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjI := hsubI hj
              exact mul_le_mul (hr_le_i₁ j hjI)
                (expX_le_stock_mul_unitProb wts hw pM hM Ustep j i₁ (hI j hjI i₁ hi₁_I) (hU_le_i₁ j hjI))
                (expX_nonneg wts pM hM Ustep j) (hr i₁)
          _ = r i₁ * φ * ∑ j ∈ (Lam wts r pM I H Ustep e).biUnion (lev I Ustep), (Ustep j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ r i₁ * φ * (norm1 Ustep : ℝ) := by
              have hle_univ : ∑ j ∈ (Lam wts r pM I H Ustep e).biUnion (lev I Ustep), (Ustep j : ℝ) ≤
                  ∑ j : Fin n, (Ustep j : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
              have hnorm_cast : (norm1 Ustep : ℝ) = ∑ j : Fin n, (Ustep j : ℝ) := by
                unfold norm1; push_cast; rfl
              rw [hnorm_cast]
              exact mul_le_mul_of_nonneg_left hle_univ (by positivity)
          _ ≤ r i₁ * φ * (C : ℝ) := by
              gcongr
              exact_mod_cast le_trans hUstep_norm hU
          _ = (C : ℝ) * φ * r i₁ := by ring
      have hcl2 := claim_2 hn wts hw r hr pM hM I hI ord hord C e he_pos H hH_spaced Ustep
        hUstep_val hUstep_mono (le_trans hUstep_norm hU) hpos' i₁ hi₁_lev hi₁_maxr
      set Λ : List ℕ := lamList wts r pM I H Ustep e
      have hΛ_sub : Λ.Sublist Hl := lamList_sublist_levelList wts r pM I Ustep e C J he_pos hC (Nat.le_ceil _)
      set ratioS : ℝ := S / (φ * r i₁)
      have hratio_ge1 : 1 ≤ ratioS := (one_le_div (mul_pos hφ_pos hr1_pos)).2 hS_lower
      have hratio_leC : ratioS ≤ C := (div_le_iff₀ (mul_pos hφ_pos hr1_pos)).2 (by linarith only [hS_upper])
      set a : ℕ := ⌊Real.log ratioS / Real.log (1 + e)⌋₊
      have ha_le_J : a ≤ J := by
        refine Nat.floor_le_of_le ?_
        have hlog_le : Real.log ratioS ≤ Real.log (C : ℝ) :=
          Real.log_le_log (by linarith only [hratio_ge1]) hratio_leC
        exact le_trans (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog1e_pos)) (Nat.le_ceil _)
      set R0 : ℝ := φ * ((1 + e) ^ a * r1)
      have hR0_bounds : (1 - e) * S ≤ R0 ∧ R0 ≤ S := by
        have hfl_le : (a : ℝ) ≤ Real.log ratioS / Real.log (1 + e) :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) (le_of_lt hlog1e_pos))
        have hfl_gt : Real.log ratioS / Real.log (1 + e) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow_le : (1 + e) ^ a ≤ ratioS := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1e_pos,
              ← Real.exp_log (by linarith only [hratio_ge1] : 0 < ratioS)]
          exact Real.exp_le_exp.2 (by rw [mul_comm]; exact (le_div_iff₀ hlog1e_pos).1 hfl_le)
        have hratio_lt : ratioS < (1 + e) ^ (a + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1e_pos,
              ← Real.exp_log (by linarith only [hratio_ge1] : 0 < ratioS)]
          apply Real.exp_lt_exp.2
          push_cast
          have h1 := (div_lt_iff₀ hlog1e_pos).1 hfl_gt
          linarith only [h1]
        have h1e_le : (1 - e) * ratioS ≤ (1 + e) ^ a := by
          have hpow_eq : (1 + e) ^ (a + 1) = (1 + e) * (1 + e) ^ a := pow_succ' _ _
          have h1 : (1 - e) * (1 + e) ≤ 1 := by nlinarith only [he_pos]
          have h2 : 0 ≤ 1 - e := by linarith only [he_lt]
          have h3 : 0 ≤ (1 + e) ^ a := by positivity
          nlinarith only [hratio_lt, hpow_eq, h1, h2, h3]
        have hR0_eq : R0 = ((1 + e) ^ a) * (φ * r i₁) := by dsimp [R0]; rw [hr1_eq]; ring
        have hS_eq : S = ratioS * (φ * r i₁) := (div_mul_cancel₀ S (ne_of_gt (mul_pos hφ_pos hr1_pos))).symm
        have hφr : 0 ≤ φ * r i₁ := le_of_lt (mul_pos hφ_pos hr1_pos)
        rw [hR0_eq, hS_eq]
        exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1e_le hφr,
               mul_le_mul_of_nonneg_right hpow_le hφr⟩
      have hR0_pos : 0 < R0 := by dsimp [R0]; rw [hr1_eq]; positivity
      set stepR : ℝ := e / (L : ℝ) * R0
      have hstepR_pos : 0 < stepR := by dsimp [stepR]; positivity
      let μf : ℕ → ℕ := fun h => ⌊Rlev wts r pM I Ustep h / stepR⌋₊
      set μ : List ℕ := Λ.map μf
      have hμ_len : μ.length = Λ.length := List.length_map _
      have hμ_sum : μ.sum ≤ B := by
        refine Nat.le_floor ?_
        have hsum_cast : (μ.sum : ℝ) = ∑ h ∈ Lam wts r pM I H Ustep e, (μf h : ℝ) := by
          have hnd : Λ.Nodup := List.nodup_reverse.2 (Finset.sort_nodup _ _)
          have htoF : Λ.toFinset = Lam wts r pM I H Ustep e := by
            ext h; simp [Λ, lamList]
          calc (μ.sum : ℝ) = ((Λ.map μf).map Nat.cast).sum := by
                have hcast : ∀ l : List ℕ, (l.sum : ℝ) = (l.map (Nat.cast : ℕ → ℝ)).sum := fun l => by
                  induction l with
                  | nil => simp
                  | cons a t ih => simp [ih]
                exact hcast _
            _ = (Λ.map fun h => (μf h : ℝ)).sum := by rw [List.map_map]; rfl
            _ = ∑ h ∈ Λ.toFinset, (μf h : ℝ) := (List.sum_toFinset _ hnd).symm
            _ = ∑ h ∈ Lam wts r pM I H Ustep e, (μf h : ℝ) := by rw [htoF]
        rw [hsum_cast]
        calc ∑ h ∈ Lam wts r pM I H Ustep e, (μf h : ℝ)
            ≤ ∑ h ∈ Lam wts r pM I H Ustep e, Rlev wts r pM I Ustep h / stepR := by
              refine Finset.sum_le_sum fun h _ => Nat.floor_le ?_
              exact div_nonneg (Finset.sum_nonneg fun j _ =>
                mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j)) (le_of_lt hstepR_pos)
          _ = S / stepR := by rw [← Finset.sum_div]
          _ ≤ 2 * (L : ℝ) / e := by
              have hS_pos : 0 ≤ S := le_trans (le_of_lt (mul_pos hφ_pos hr1_pos)) hS_lower
              have hS_le : S ≤ 2 * R0 := by nlinarith only [hR0_bounds.1, he_lt, hS_pos]
              have hdiv_eq : S / stepR = S * (L : ℝ) / (e * R0) := by
                dsimp [stepR]; field_simp
              rw [hdiv_eq, div_le_div_iff₀ (mul_pos he_pos hR0_pos) he_pos]
              have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
              have hmul : S * (L : ℝ) * e ≤ 2 * R0 * (L : ℝ) * e := by gcongr
              linarith only [hmul]
      let Rt : ℕ → ℝ := fun h => (μf h : ℝ) * stepR
      have hRt_spec : ∀ h ∈ Lam wts r pM I H Ustep e,
          Rlev wts r pM I Ustep h - e / (H.card : ℝ) * R0 ≤ Rt h ∧
          Rt h ≤ Rlev wts r pM I Ustep h := by
        intro h _
        rw [hH_card]
        have hRnn : 0 ≤ Rlev wts r pM I Ustep h :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j)
        have h1 : (μf h : ℝ) ≤ Rlev wts r pM I Ustep h / stepR :=
          Nat.floor_le (div_nonneg hRnn (le_of_lt hstepR_pos))
        have h2 : Rlev wts r pM I Ustep h / stepR < (μf h : ℝ) + 1 := Nat.lt_floor_add_one _
        constructor
        · have := (div_lt_iff₀ hstepR_pos).1 h2
          dsimp [Rt, stepR] at this ⊢; linarith
        · exact (le_div_iff₀ hstepR_pos).1 h1
      have hlev_ne : ∀ h ∈ Lam wts r pM I H Ustep e, (lev I Ustep h).Nonempty := by
        intro h hh
        have hRge : e / (H.card : ℝ) * Rlev wts r pM I Ustep (hMin wts r pM I H Ustep) ≤
            Rlev wts r pM I Ustep h := (Finset.mem_filter.1 hh).2
        have hRpos : 0 < Rlev wts r pM I Ustep h := by
          have hcard_pos : (0 : ℝ) < H.card := by rw [hH_card]; exact_mod_cast (by omega : 0 < L)
          exact lt_of_lt_of_le (mul_pos (div_pos he_pos hcard_pos) (hhMin_eq ▸ hR_i₁_pos)) hRge
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [Rlev, hemp] at hRpos
      let Eh : ℕ → ℝ := fun h =>
        if hne : (lev I Ustep h).Nonempty then expX wts pM Ustep hne.choose else 0
      have hEh_eq : ∀ h ∈ Lam wts r pM I H Ustep e, ∀ i ∈ lev I Ustep h,
          expX wts pM Ustep i = Eh h := by
        intro h hh i hi
        have hne := hlev_ne h hh
        simp only [Eh, dif_pos hne]
        have hc := hne.choose_spec
        exact expX_eq_of_eq_stock_weight wts hw pM hM Ustep i hne.choose
          (hI i (Finset.mem_filter.1 hi).1 hne.choose (Finset.mem_filter.1 hc).1)
          ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hc).2.symm)
      let νf : ℕ → ℤ := fun h => ⌈Real.log (Eh h / φ) / Real.log (1 + e)⌉
      set ν : List ℤ := Λ.map νf
      have hν_len : ν.length = Λ.length := List.length_map _
      have hν_bounds : ∀ z ∈ ν, lo ≤ z ∧ z ≤ hi := by
        intro z hz
        rcases List.mem_map.1 hz with ⟨h, hhΛ, rfl⟩
        have hhLam : h ∈ Lam wts r pM I H Ustep e := by simpa [Λ, lamList] using hhΛ
        have hne := hlev_ne h hhLam
        have hc := hne.choose_spec
        have hcl2_h := hcl2.1 h hhLam hne.choose hc
        have hEh_def : Eh h = expX wts pM Ustep hne.choose := by simp [Eh, dif_pos hne]
        rw [hH_card] at hcl2_h
        have hlo_ratio : e / ((n : ℝ) * (L : ℝ)) ≤ Eh h / φ := by
          rw [hEh_def]; exact (le_div_iff₀ hφ_pos).2 hcl2_h.1
        have hhi_ratio : Eh h / φ ≤ C := by
          rw [hEh_def]; exact (div_le_iff₀ hφ_pos).2 hcl2_h.2
        constructor
        · have h1 : (lo : ℝ) ≤ Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e) := Int.floor_le _
          have h2 : Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e) ≤
              Real.log (Eh h / φ) / Real.log (1 + e) := by
            gcongr
          have h3 : Real.log (Eh h / φ) / Real.log (1 + e) ≤ (νf h : ℝ) := Int.le_ceil _
          exact_mod_cast le_trans h1 (le_trans h2 h3)
        · have h1 : Real.log (Eh h / φ) / Real.log (1 + e) ≤ (J : ℝ) := by
            calc Real.log (Eh h / φ) / Real.log (1 + e)
                ≤ Real.log (C : ℝ) / Real.log (1 + e) := by
                  gcongr; exact lt_of_lt_of_le (div_pos he_pos (by linarith)) hlo_ratio
              _ ≤ (J : ℝ) := Nat.le_ceil _
          have h2 : νf h ≤ (J : ℤ) := Int.ceil_le.2 (by exact_mod_cast h1)
          omega
      have hν_pair : ν.Pairwise (· ≥ ·) := by
        have hΛ_pair : Λ.Pairwise (· > ·) := by
          rw [show Λ = ((Lam wts r pM I H Ustep e).sort (· ≤ ·)).reverse from rfl,
              List.pairwise_reverse]
          have hle := Finset.pairwise_sort (Lam wts r pM I H Ustep e) (· ≤ ·)
          have hnd := Finset.sort_nodup (Lam wts r pM I H Ustep e) (· ≤ ·)
          exact (List.pairwise_and_iff.2 ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
        rw [List.pairwise_map]
        refine hΛ_pair.imp_of_mem fun {h₁ h₂} hh₁ hh₂ hlt => ?_
        have h1Lam : h₁ ∈ Lam wts r pM I H Ustep e := by simpa [Λ, lamList] using hh₁
        have h2Lam : h₂ ∈ Lam wts r pM I H Ustep e := by simpa [Λ, lamList] using hh₂
        have hne1 := hlev_ne h₁ h1Lam
        have hne2 := hlev_ne h₂ h2Lam
        have hE_le : Eh h₂ ≤ Eh h₁ := by
          rw [← hEh_eq h₁ h1Lam hne1.choose hne1.choose_spec,
              ← hEh_eq h₂ h2Lam hne2.choose hne2.choose_spec]
          exact hcl2.2 h₁ h1Lam h₂ h2Lam hlt hne1.choose hne1.choose_spec hne2.choose hne2.choose_spec
        have hE2_pos : 0 < Eh h₂ := by
          have hcl := (hcl2.1 h₂ h2Lam hne2.choose hne2.choose_spec).1
          rw [hH_card] at hcl
          rw [← hEh_eq h₂ h2Lam hne2.choose hne2.choose_spec]
          exact lt_of_lt_of_le (mul_pos (div_pos he_pos (by linarith)) hφ_pos) hcl
        exact Int.ceil_mono (div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos hE2_pos hφ_pos) (div_le_div_of_nonneg_right hE_le (le_of_lt hφ_pos)))
          (le_of_lt hlog1e_pos))
      let Et : ℕ → ℝ := fun h => φ * (1 + e) ^ (νf h)
      have hEt_spec : ∀ h ∈ Lam wts r pM I H Ustep e, ∀ i ∈ lev I Ustep h,
          expX wts pM Ustep i ≤ Et h ∧ Et h ≤ (1 + e) * expX wts pM Ustep i := by
        intro h hh i hi
        rw [hEh_eq h hh i hi]
        have hne := hlev_ne h hh
        have hEh_pos : 0 < Eh h := by
          have hcl := (hcl2.1 h hh hne.choose hne.choose_spec).1
          rw [hH_card] at hcl
          rw [← hEh_eq h hh hne.choose hne.choose_spec]
          exact lt_of_lt_of_le (mul_pos (div_pos he_pos (by linarith)) hφ_pos) hcl
        have hcl_le : Real.log (Eh h / φ) / Real.log (1 + e) ≤ (νf h : ℝ) := Int.le_ceil _
        have hcl_lt : (νf h : ℝ) < Real.log (Eh h / φ) / Real.log (1 + e) + 1 :=
          Int.ceil_lt_add_one _
        have hlow : Eh h / φ ≤ (1 + e) ^ (νf h) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos h1e_pos,
              ← Real.exp_log (div_pos hEh_pos hφ_pos)]
          exact Real.exp_le_exp.2 (by rw [mul_comm]; exact (div_le_iff₀ hlog1e_pos).1 hcl_le)
        have hhigh : (1 + e) ^ (νf h) ≤ (1 + e) * (Eh h / φ) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos h1e_pos]
          have hrhs : (1 + e) * (Eh h / φ) =
              Real.exp (Real.log (1 + e) + Real.log (Eh h / φ)) := by
            rw [Real.exp_add, Real.exp_log h1e_pos, Real.exp_log (div_pos hEh_pos hφ_pos)]
          rw [hrhs]
          apply Real.exp_le_exp.2
          have := (lt_div_iff₀ hlog1e_pos).1 (by linarith : (νf h : ℝ) - 1 < Real.log (Eh h / φ) / Real.log (1 + e))
          linarith
        dsimp [Et]
        constructor
        · exact (div_le_iff₀ hφ_pos).1 hlow |> fun h => by linarith
        · have := mul_le_mul_of_nonneg_left hhigh (le_of_lt hφ_pos)
          have heq : φ * ((1 + e) * (Eh h / φ)) = (1 + e) * Eh h := by field_simp
          linarith
      obtain ⟨ks, hks_eq, hL9_off, hL9_rev, hL9_norm⟩ :=
        lemma_9 hn wts hw r hr pM hM I hI ord hord C e he_pos H hH_spaced U hU Ustep
          hUstep_off hUstep_val hUstep_mono hUstep_off_exp hUstep_rev hUstep_norm hpos'
          R0 Rt Et hR0_bounds hRt_spec hEt_spec
      have htaus_eq :
          ((μ.zip ν).map fun p => (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) =
          Λ.map (fun h => Rt h / Et h) := by
        have hzip : μ.zip ν = Λ.map (fun h => (μf h, νf h)) := by
          dsimp [μ, ν]
          induction Λ with
          | nil => rfl
          | cons h t ih => simp [ih]
        rw [hzip, List.map_map]
        refine List.map_congr_left fun h _ => ?_
        simp only [Function.comp_apply, Rt, Et, stepR, R0]
        have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
        field_simp [hφ_ne]
      have hV_mem : stepVec ord Λ ks ∈ acc :=
        hcand Λ hΛ_sub a ha_le_J μ hμ_len hμ_sum ν hν_len hν_bounds hν_pair ks
          (by rw [htaus_eq]; exact hks_eq)
      have h3e : 3 * e = ε := by dsimp [e]; ring
      rw [h3e] at hL9_rev
      exact ⟨stepVec ord Λ ks, hV_mem, hL9_off, hL9_rev, hL9_norm⟩
  · push Not at hpos
    have hsum_step0 : ∑ i ∈ I, r i * expX wts pM Ustep i = 0 := by
      have hdisj : Set.PairwiseDisjoint (H : Set ℕ) (lev I Ustep) := by
        intro h₁ _ h₂ _ hne
        refine Finset.disjoint_left.2 fun j hj₁ hj₂ => ?_
        exact hne ((Finset.mem_filter.1 hj₁).2.symm.trans (Finset.mem_filter.1 hj₂).2)
      have hcov : H.biUnion (lev I Ustep) = I := by
        ext j; simp only [Finset.mem_biUnion, lev, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hj, _⟩ => hj, fun hj => ⟨Ustep j, hUstep_val j hj, hj, rfl⟩⟩
      rw [← hcov, Finset.sum_biUnion hdisj]
      refine Finset.sum_eq_zero fun h hh => ?_
      exact le_antisymm (hpos h hh)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM Ustep j))
    have hsum_U0 : ∑ i ∈ I, r i * expX wts pM U i = 0 := by
      have hnn : 0 ≤ ∑ i ∈ I, r i * expX wts pM U i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hr j) (expX_nonneg wts pM hM U j)
      rw [hsum_step0] at hUstep_rev
      nlinarith
    refine ⟨0, h0mem, universal_zero_of_rev_zero wts hw r hr pM hM I ε U (by rw [hsum_U0]; simp)⟩

end SolTheorem3

open SolTheorem3 in
theorem solution : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (n C : ℕ), 1 ≤ n → 1 ≤ C → ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
    ∀ (I : Finset (Fin n)) (ord : List (Fin n)), IsPriceOrder r I ord → ∀ ε : ℝ, 0 < ε →
    ∀ x ∈ ((family r ord C ε).run 0).support,
      (x.1.length : ℝ) ≤ c₁ * ((n * C : ℕ) : ℝ) ^ (c₂ / ε ^ 2) ∧
      (x.2 : ℝ) ≤ c₁ * ((n * C : ℕ) : ℝ) ^ (c₂ / ε ^ 2) ∧
      ∀ wts : Weights n, wts.Pos → wts.UniformOn I → ∀ pM : ℕ →₀ ℝ, IsLaw pM →
        IsUniversal wts r pM C ε I x.1 := by
  refine ⟨12, 1000, by norm_num, by norm_num, ?_⟩
  intro n C hn hC r hr I ord hord ε hε x hx
  have hMC_ge1 : (1 : ℝ) ≤ ((n * C : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hC
  have hpow_ge1 : (1 : ℝ) ≤ ((n * C : ℕ) : ℝ) ^ (1000 / ε ^ 2) :=
    Real.one_le_rpow hMC_ge1 (by positivity)
  have hord_len : ord.length ≤ n := by
    have h1 : ord.length = ord.toFinset.card := (List.toFinset_card_of_nodup hord.1).symm
    rw [h1]
    exact le_trans (Finset.card_le_univ _) (by simp)
  -- Case 1: ord = [] ∨ 1 ≤ ε
  by_cases hstop : ord = [] ∨ 1 ≤ ε
  · have hdet1 : DetP (family r ord C ε) (fun acc c => acc = [0] ∧ c = 2) := by
      unfold family
      refine DetP_opn_bind (P := fun acc c => acc = [0] ∧ c = 0) ?_
        (fun acc c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
      simp only [decide_eq_true_eq, hstop, ↓reduceIte]
      exact DetP_pure ⟨rfl, rfl⟩
    rcases hdet1 0 with ⟨acc, cost, hrun, rfl, rfl⟩
    have hx' : x = ([0], 2) := by
      rw [hrun, zero_add, PMF.support_pure, Set.mem_singleton_iff] at hx
      exact hx
    subst hx'
    refine ⟨by simp only [List.length_singleton, Nat.cast_one]; linarith,
            by simp only [Nat.cast_ofNat]; linarith, ?_⟩
    intro wts hw _ pM hM U _
    refine ⟨0, List.mem_cons_self, ?_⟩
    rcases hstop with hnil | hε1
    · have hIempty : I = ∅ := by
        ext i; simp [← hord.2.1 i, hnil]
      subst hIempty
      have hsw : swap ∅ U 0 = U := by ext j; simp [swap]
      rw [hsw]
      exact ⟨fun _ _ => le_rfl, by simp, le_rfl⟩
    · refine universal_zero_of_rev_zero wts hw r hr pM hM I ε U ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (expX_nonneg wts pM hM U i))
  · push Not at hstop
    rcases hstop with ⟨hord_ne, hε_lt1⟩
    -- Case 2: n * C ≤ 1
    by_cases htiny : n * C ≤ 1
    · have hn1 : n = 1 := by nlinarith
      have hC1 : C = 1 := by nlinarith
      have hdet2 : DetP (family r ord C ε) (fun acc c =>
          acc = 0 :: ord.map (fun i => Pi.single i 1) ∧ c = 2 + 2 + 2 * (n + 1) * (ord.length + 1)) := by
        unfold family
        refine DetP_opn_bind (P := fun acc c =>
            acc = 0 :: ord.map (fun i => Pi.single i 1) ∧ c = 2 + 2 * (n + 1) * (ord.length + 1)) ?_
          (fun acc c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        have hstop_f : decide (ord = [] ∨ 1 ≤ ε) = false := by
          simp [hord_ne, not_le.2 hε_lt1]
        simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
        refine DetP_opn_bind (P := fun acc c =>
            acc = 0 :: ord.map (fun i => Pi.single i 1) ∧ c = 2 * (n + 1) * (ord.length + 1)) ?_
          (fun acc c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        simp only [decide_eq_true_eq, htiny, ↓reduceIte]
        exact DetP_opn ⟨rfl, rfl⟩
      rcases hdet2 0 with ⟨acc, cost, hrun, rfl, rfl⟩
      have hx' : x = (0 :: ord.map (fun i => Pi.single i 1), 2 + 2 + 2 * (n + 1) * (ord.length + 1)) := by
        rw [hrun, zero_add, PMF.support_pure, Set.mem_singleton_iff] at hx
        exact hx
      subst hx'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_map]
        have h1 : ((ord.length + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : ord.length + 1 ≤ 2)
        linarith
      · have hcost : (2 + 2 + 2 * (n + 1) * (ord.length + 1) : ℕ) ≤ 12 := by
          have : ord.length ≤ 1 := by omega
          nlinarith
        have hcostR : ((2 + 2 + 2 * (n + 1) * (ord.length + 1) : ℕ) : ℝ) ≤ 12 := by
          exact_mod_cast hcost
        linarith
      · intro wts _ _ pM hM U hU
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∈ ord := List.exists_mem_of_ne_nil ord hord_ne
        have hall : ∀ j : Fin n, j = i₀ := fun j => Fin.ext (by omega)
        have hI_univ : ∀ j : Fin n, j ∈ I := fun j => by
          rw [hall j, ← hord.2.1]; exact hi₀
        have hUi₀ : U i₀ ≤ 1 := by
          have : U i₀ ≤ norm1 U :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        by_cases h0 : U i₀ = 0
        · refine ⟨0, List.mem_cons_self, ?_⟩
          have hsw : swap I U 0 = U := by
            ext j; rw [hall j]; simp [swap, hI_univ i₀, h0]
          rw [hsw]
          exact ⟨fun _ _ => le_rfl, mul_le_of_le_one_left
            (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (expX_nonneg wts pM hM U i))
            (by linarith), le_rfl⟩
        · have h1 : U i₀ = 1 := by omega
          refine ⟨Pi.single i₀ 1, List.mem_cons_of_mem _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩), ?_⟩
          have hsw : swap I U (Pi.single i₀ 1) = U := by
            ext j; rw [hall j]; simp [swap, hI_univ i₀, h1]
          rw [hsw]
          exact ⟨fun _ _ => le_rfl, mul_le_of_le_one_left
            (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (expX_nonneg wts pM hM U i))
            (by linarith), le_rfl⟩
    · -- Case 3: ord ≠ [], ε < 1, 2 ≤ n * C
      have hM2 : 2 ≤ n * C := by omega
      set e : ℝ := ε / 3
      have he_pos : 0 < e := by positivity
      have he_lt : e < 1 / 3 := by dsimp [e]; linarith
      have hlog1e_pos : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
      set J : ℕ := ⌈Real.log (C : ℝ) / Real.log (1 + e)⌉₊
      set Hl : List ℕ := levelList e C J
      set L : ℕ := Hl.length
      set r1 : ℝ := (ord.head?.map r).getD 0
      set rs : List ℝ := ord.map r
      set B : ℕ := ⌊2 * (L : ℝ) / e⌋₊
      set lo : ℤ := ⌊Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e)⌋
      set hi : ℤ := (J : ℤ) + 1
      have hHl_props := levelList_props e he_pos C J hC (Nat.le_ceil _)
      have hL_ge2 : 2 ≤ L := hHl_props.2.2.2.1
      have hL_le : L ≤ J + 3 := hHl_props.2.2.2.2.1
      have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL_ge2
        nlinarith
      have hlo_le0 : lo ≤ 0 := by
        refine Int.floor_le_iff.2 ?_
        have hdiv_lt : e / ((n : ℝ) * (L : ℝ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        have hlog_neg : Real.log (e / ((n : ℝ) * (L : ℝ))) < 0 :=
          Real.log_neg (div_pos he_pos (by linarith)) hdiv_lt
        have : Real.log (e / ((n : ℝ) * (L : ℝ))) / Real.log (1 + e) < 0 :=
          div_neg_of_neg_of_pos hlog_neg hlog1e_pos
        norm_num; linarith
      have hlohi : lo ≤ hi := by omega
      set d : ℕ := (hi - lo).toNat
      set C_emit : ℕ := L * (L + d + 7) + 2 * (n + L + 1) + 2 * (n + n + 1) + 1
      set C_ni : ℕ := (d + L).choose L * (L + 1 + C_emit)
      set L_ni : ℕ := (d + L).choose L
      set C_comp : ℕ := (B + L).choose L * (L + 1 + C_ni)
      set L_comp : ℕ := (B + L).choose L * L_ni
      set C_a : ℕ := (J + 1) * (1 + (J + 2 + C_comp))
      set L_a : ℕ := (J + 1) * L_comp
      set C_pre : ℕ := 2 + 2 + 1 + 5 + 6 * (J + 3) + 1 + 2 + ord.length * (1 + (ord.length + 2)) + 4 + 8 + 1
      set A_acc : List (Fin n → ℕ) → Prop := fun acc =>
          (0 : Fin n → ℕ) ∈ acc ∧
          (∀ (Λ : List ℕ), Λ.Sublist Hl →
            ∀ (a : ℕ), a ≤ J →
            ∀ (μ : List ℕ), μ.length = Λ.length → μ.sum ≤ B →
            ∀ (ν : List ℤ), ν.length = Λ.length → (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) → ν.Pairwise (· ≥ ·) →
            ∀ (ks : List ℕ),
              greedyLengths rs ((μ.zip ν).map fun p =>
                (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks →
              stepVec ord Λ ks ∈ acc) ∧
          acc.length ≤ 1 + 2 ^ L * L_a
      have hdet : DetP (family r ord C ε) (fun acc c => A_acc acc ∧ c ≤ C_pre + 2 ^ L * (1 + C_a)) := by
        unfold family
        have hcost_split : C_pre + 2 ^ L * (1 + C_a) =
            2 + (2 + (1 + (5 + (6 * (J + 3) + (1 + (2 +
              (ord.length * (1 + (ord.length + 2)) + (4 + (8 + (1 + 2 ^ L * (1 + C_a))))))))))) := by
          dsimp [C_pre]; omega
        rw [hcost_split]
        refine DetP_opn_bind_le ?_
        have hstop_f : decide (ord = [] ∨ 1 ≤ ε) = false := by simp [hord_ne, not_le.2 hε_lt1]
        simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
        refine DetP_opn_bind_le ?_
        have htiny_f : decide (n * C ≤ 1) = false := by simp [htiny]
        simp only [htiny_f, Bool.false_eq_true, ↓reduceIte]
        refine DetP_opn_bind_le ?_
        refine DetP_opn_bind_le ?_
        refine DetP_opn_bind_le ?_
        refine DetP_opn_bind_le ?_
        refine DetP_opn_bind_le ?_
        have hrs_det : DetP (foldP ord (fun rs i => opn (rs.length + 2) (rs ++ [r i])) [])
            (fun rs' c => rs' = rs ∧ c ≤ ord.length * (1 + (ord.length + 2))) := by
          refine DetP_weaken (DetP_append_map ord r (fun len _ => len + 2)
            (ord.length + 2) [] (fun len _ _ hlen => by simp at hlen; omega)) ?_
          intro rs' c ⟨h1, h2⟩; exact ⟨by simpa [rs] using h1, h2⟩
        refine DetP_weaken (DetP_bind' hrs_det
          (Q := fun _ _ acc c => A_acc acc ∧ c ≤ 4 + (8 + (1 + 2 ^ L * (1 + C_a)))) fun rs' _ hrs' => by
          rw [hrs'.1]
          refine DetP_opn_bind_le (A := A_acc) (K := 8 + (1 + 2 ^ L * (1 + C_a))) ?_
          refine DetP_opn_bind_le (A := A_acc) (K := 1 + 2 ^ L * (1 + C_a)) ?_
          refine DetP_opn_bind_le (A := A_acc) (K := 2 ^ L * (1 + C_a)) ?_
          refine DetP_weaken (DetP_foldSubsets_acc Hl _
            (fun Λ v => ∃ a ≤ J, ∃ μ : List ℕ, μ.length = Λ.length ∧ μ.sum ≤ B ∧
              ∃ ν : List ℤ, ν.length = Λ.length ∧ (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) ∧
                ν.Pairwise (· ≥ ·) ∧
              ∃ ks, greedyLengths rs ((μ.zip ν).map fun p =>
                (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks ∧
                v = stepVec ord Λ ks)
            L_a C_a [0] ?_) ?_
          · intro acc Λ hΛsub
            have hΛL : Λ.length ≤ L := hΛsub.length_le
            refine DetP_weaken (DetP_foldP_acc (List.range (J + 1)) _
              (fun a v => ∃ μ : List ℕ, μ.length = Λ.length ∧ μ.sum ≤ B ∧
                ∃ ν : List ℤ, ν.length = Λ.length ∧ (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) ∧
                  ν.Pairwise (· ≥ ·) ∧
                ∃ ks, greedyLengths rs ((μ.zip ν).map fun p =>
                  (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks ∧
                  v = stepVec ord Λ ks)
              L_comp (J + 2 + C_comp) acc ?_) ?_
            · intro acc₁ a ha
              have haJ : a ≤ J := by rw [List.mem_range] at ha; omega
              let A_inner : List (Fin n → ℕ) → Prop := fun acc' =>
                (∀ v ∈ acc₁, v ∈ acc') ∧
                (∀ v, (∃ μ : List ℕ, μ.length = Λ.length ∧ μ.sum ≤ B ∧
                  ∃ ν : List ℤ, ν.length = Λ.length ∧ (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) ∧
                    ν.Pairwise (· ≥ ·) ∧
                  ∃ ks, greedyLengths rs ((μ.zip ν).map fun p =>
                    (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks ∧
                    v = stepVec ord Λ ks) → v ∈ acc') ∧
                acc'.length ≤ acc₁.length + L_comp
              refine DetP_weaken (DetP_opn_bind_le (A := A_inner) (K := C_comp) ?_)
                (fun acc' c ⟨hA, hc⟩ => ⟨hA.1, hA.2.1, hA.2.2, by omega⟩)
              refine DetP_weaken (DetP_foldComps_acc Λ.length B _
                (fun μ v => ∃ ν : List ℤ, ν.length = Λ.length ∧
                  (∀ z ∈ ν, lo ≤ z ∧ z ≤ hi) ∧ ν.Pairwise (· ≥ ·) ∧
                  ∃ ks, greedyLengths rs ((μ.zip ν).map fun p =>
                    (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks ∧
                    v = stepVec ord Λ ks)
                L_ni C_ni acc₁ ?_) ?_
              · intro acc₂ μ hμlen hμsum
                refine DetP_weaken (DetP_foldNoninc_acc Λ.length lo hi hlohi _
                  (fun ν v => ∃ ks, greedyLengths rs ((μ.zip ν).map fun p =>
                    (p.1 : ℝ) * (e / L) * ((1 + e) ^ a * r1) / (1 + e) ^ p.2) = some ks ∧
                    v = stepVec ord Λ ks)
                  1 C_emit acc₂ ?_) ?_
                · intro acc₃ ν hνlen hνb _
                  refine DetP_weaken (DetP_emitCandidate ord rs e L ((1 + e) ^ a * r1)
                    Λ μ ν acc₃ d hord_len (by simp [rs]) hΛL hμlen hνlen ?_) ?_
                  · intro z hz; have := hνb z hz; omega
                  · intro acc₄ c ⟨h1, h2, h3, h4⟩
                    exact ⟨h1, fun v ⟨ks, hks, hv⟩ => hv ▸ h2 ks hks, h3, h4⟩
                · intro acc₄ c ⟨h1, h2, h3, h4⟩
                  refine ⟨h1, ?_, ?_, ?_⟩
                  · rintro v ⟨ν, hνlen, hνb, hνp, ks, hks, rfl⟩
                    exact h2 ν hνlen hνb hνp _ ⟨ks, hks, rfl⟩
                  · have hc := choose_add_mono d hΛL
                    simp only [mul_one] at h3
                    exact le_trans h3 (Nat.add_le_add_left hc _)
                  · exact le_trans h4 (Nat.mul_le_mul (choose_add_mono d hΛL) (by omega))
              · intro acc₃ c ⟨h1, h2, h3, h4⟩
                refine ⟨⟨h1, ?_, ?_⟩, ?_⟩
                · rintro v ⟨μ, hμlen, hμsum, rest⟩
                  exact h2 μ hμlen hμsum v rest
                · exact le_trans h3 (Nat.add_le_add_left
                    (Nat.mul_le_mul_right _ (choose_add_mono B hΛL)) _)
                · exact le_trans h4 (Nat.mul_le_mul (choose_add_mono B hΛL) (by omega))
            · intro acc₂ c ⟨h1, h2, h3, h4⟩
              rw [List.length_range] at h3 h4
              exact ⟨h1, fun v ⟨a, haJ, rest⟩ => h2 a (List.mem_range.2 (by omega)) v rest, h3, h4⟩
          · intro acc' c ⟨h1, h2, h3, h4⟩
            exact ⟨⟨h1 0 List.mem_cons_self,
              fun Λ hΛ a haJ μ hμlen hμsum ν hνlen hνb hνp ks hks =>
                h2 Λ hΛ _ ⟨a, haJ, μ, hμlen, hμsum, ν, hνlen, hνb, hνp, ks, hks, rfl⟩,
              by simpa [L] using h3⟩, Nat.le_of_succ_le h4⟩) ?_
        rintro acc' _ ⟨rs', c₁, c₂, ⟨_, hc₁⟩, ⟨hA, hc₂⟩, rfl⟩
        exact ⟨hA, by omega⟩
      rcases hdet 0 with ⟨acc, cost, hrun, ⟨h0mem, hcand, hlen_acc⟩, hcost_acc⟩
      have hx_eq : x = (acc, cost) := by
        rw [hrun, zero_add, PMF.support_pure, Set.mem_singleton_iff] at hx
        exact hx
      subst hx_eq
      have hsc := case3_size_cost_bound n C J L B d ord.length ε hn hC hM2 hord_len hε hε_lt1
        rfl hL_ge2 hL_le rfl rfl
      refine ⟨le_trans (by exact_mod_cast hlen_acc) hsc.1,
              le_trans (by exact_mod_cast hcost_acc) hsc.2, ?_⟩
      exact case3_universal hn hC r hr I ord hord hord_ne ε hε hε_lt1 acc h0mem hcand
