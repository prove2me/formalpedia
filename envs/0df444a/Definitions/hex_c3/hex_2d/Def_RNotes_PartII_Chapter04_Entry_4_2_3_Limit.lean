-- Prove2me | Definitions.hex_c3.hex_2d.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_3_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:21:00.514682+00:00
-- url     : https://prove2.me/theorems/c32d85bd-a0de-564f-8ba6-3a16cc786a01
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_3_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_3_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_3_Limit of the rnote repository at 10f18208.

import Definitions.hex_ee.hex_9c.Def_RNotes_PartII_Chapter04_Entry_4_2_3
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.3: cutoff limits

The terminating Watson identity retains two cutoff coefficients.  Keeping
them explicit makes their pointwise limits and the domination needed for the
passage to infinite series independent of the finite hypergeometric algebra.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_3

open RNotes
open Filter Topology

noncomputable section

noncomputable def leftCutoffCoeff (A b q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    Upstream.finiteQPoch A q (N + 1) *
        Upstream.finiteQPoch q q N /
      (Upstream.finiteQPoch (-b * q) q N *
        Upstream.finiteQPoch q q (N - n))
  else 0

noncomputable def rightCutoffCoeff (A q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    Upstream.finiteQPoch q q N /
      (Upstream.finiteQPoch q q (N - n) *
        Upstream.finiteQPoch (A * q ^ (N + 1)) q n)
  else 0

noncomputable def leftCutoffTerm
    (A b c q : ℂ) (N n : ℕ) : ℂ :=
  leftCutoffCoeff A b q N n * leftTerm A b c q n

noncomputable def rightCutoffTerm
    (A b c q : ℂ) (N n : ℕ) : ℂ :=
  rightCutoffCoeff A q N n * rightTerm A b c q n

theorem leftCutoffCoeff_tendsto (A b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) (n : ℕ) :
    Tendsto (fun N : ℕ => leftCutoffCoeff A b q N n) atTop
      (𝓝 (prefactor A b q)) := by
  have hb' : ∀ k : ℕ, Upstream.finiteQPoch (-b * q) q k ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hb
  have hbInf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hb'
  have hA := (tendsto_finiteQPoch_atTop A q hq).comp
    (tendsto_add_atTop_nat 1)
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hbN := tendsto_finiteQPoch_atTop (-b * q) q hq
  have hqSub := hqN.comp (Filter.tendsto_sub_atTop_nat n)
  have hmain := (hA.mul hqN).div (hbN.mul hqSub)
    (mul_ne_zero hbInf (eulerPochhammerInfinity_ne_zero q hq))
  have hevent : ∀ᶠ N : ℕ in atTop,
      leftCutoffCoeff A b q N n =
        Upstream.finiteQPoch A q (N + 1) *
            Upstream.finiteQPoch q q N /
          (Upstream.finiteQPoch (-b * q) q N *
            Upstream.finiteQPoch q q (N - n)) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    simp [leftCutoffCoeff, hN]
  have hlimit :
      qPochhammerInfinity A q * qPochhammerInfinity q q /
          (qPochhammerInfinity (-b * q) q *
            qPochhammerInfinity q q) =
        prefactor A b q := by
    unfold prefactor
    field_simp [hbInf, eulerPochhammerInfinity_ne_zero q hq]
  rw [← hlimit]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_leftCutoffCoeff_norm_bound (A b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N n : ℕ, ‖leftCutoffCoeff A b q N n‖ ≤ C := by
  have hb' : ∀ k : ℕ, Upstream.finiteQPoch (-b * q) q k ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hb
  have hbInf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hb'
  obtain ⟨CA, hCA⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound A q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b * q) q hq hbInf
  obtain ⟨Cqi, hCqi⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (eulerPochhammerInfinity_ne_zero q hq)
  have hCA0 : 0 ≤ CA :=
    (norm_nonneg (Upstream.finiteQPoch A q 0)).trans (hCA 0)
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hCq 0)
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Upstream.finiteQPoch (-b * q) q 0)⁻¹).trans (hCb 0)
  have hCqi0 : 0 ≤ Cqi :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCqi 0)
  refine ⟨CA * Cq * Cb * Cqi, by positivity, fun N n => ?_⟩
  unfold leftCutoffCoeff
  split_ifs
  · simp only [div_eq_mul_inv, mul_inv, norm_mul]
    have hnum :
        ‖Upstream.finiteQPoch A q (N + 1)‖ *
            ‖Upstream.finiteQPoch q q N‖ ≤ CA * Cq :=
      mul_le_mul (hCA (N + 1)) (hCq N) (norm_nonneg _) hCA0
    have hden :
        ‖(Upstream.finiteQPoch (-b * q) q N)⁻¹‖ *
            ‖(Upstream.finiteQPoch q q (N - n))⁻¹‖ ≤ Cb * Cqi :=
      mul_le_mul (hCb N) (hCqi (N - n)) (norm_nonneg _) hCb0
    calc
      _ = (‖Upstream.finiteQPoch A q (N + 1)‖ *
            ‖Upstream.finiteQPoch q q N‖) *
          (‖(Upstream.finiteQPoch (-b * q) q N)⁻¹‖ *
            ‖(Upstream.finiteQPoch q q (N - n))⁻¹‖) := by ring
      _ ≤ (CA * Cq) * (Cb * Cqi) :=
        mul_le_mul hnum hden (by positivity) (by positivity)
      _ = CA * Cq * Cb * Cqi := by ring
  · simp only [norm_zero]
    positivity

theorem leftCutoffTerm_tendsto (A b c q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) (n : ℕ) :
    Tendsto (fun N : ℕ => leftCutoffTerm A b c q N n) atTop
      (𝓝 (prefactor A b q * leftTerm A b c q n)) := by
  simpa [leftCutoffTerm] using
    (leftCutoffCoeff_tendsto A b q hq hb n).mul_const
      (leftTerm A b c q n)

theorem leftCutoffTerm_tsum_tendsto (A b c q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, leftCutoffTerm A b c q N n) atTop
      (𝓝 (prefactor A b q * leftSeries A b c q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_leftCutoffCoeff_norm_bound A b q hq hb
  have hbound : Summable (fun n : ℕ => C * ‖leftTerm A b c q n‖) :=
    (leftTerm_summable A b c q hq hc).norm.mul_left C
  have hlimit := tendsto_tsum_of_dominated_convergence hbound
    (fun n => leftCutoffTerm_tendsto A b c q hq hb n)
    (Eventually.of_forall fun N n => by
      rw [leftCutoffTerm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC N n) (norm_nonneg _))
  simpa [leftSeries, tsum_mul_left] using hlimit

theorem rightCutoffCoeff_tendsto (A q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => rightCutoffCoeff A q N n) atTop (𝓝 1) := by
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hqInf := eulerPochhammerInfinity_ne_zero q hq
  have hqSub := hqN.comp (Filter.tendsto_sub_atTop_nat n)
  have htail := tendsto_finiteQPoch_parameter_qpow (A * q) q hq n
  have hparameter :
      (fun N : ℕ => Upstream.finiteQPoch ((A * q) * q ^ N) q n) =
        fun N : ℕ => Upstream.finiteQPoch (A * q ^ (N + 1)) q n := by
    funext N
    apply congrArg (fun z : ℂ => Upstream.finiteQPoch z q n)
    rw [pow_succ]
    ring
  rw [hparameter] at htail
  have hmain := hqN.div (hqSub.mul htail) (mul_ne_zero hqInf one_ne_zero)
  have hevent : ∀ᶠ N : ℕ in atTop,
      rightCutoffCoeff A q N n =
        Upstream.finiteQPoch q q N /
          (Upstream.finiteQPoch q q (N - n) *
            Upstream.finiteQPoch (A * q ^ (N + 1)) q n) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    simp [rightCutoffCoeff, hN]
  have hlimit :
      qPochhammerInfinity q q /
          (qPochhammerInfinity q q * 1) = 1 := by
    field_simp [hqInf]
  rw [← hlimit]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem rightCutoffTerm_tendsto (A b c q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => rightCutoffTerm A b c q N n) atTop
      (𝓝 (rightTerm A b c q n)) := by
  simpa [rightCutoffTerm] using
    (rightCutoffCoeff_tendsto A q hq n).mul_const
      (rightTerm A b c q n)

/-- A uniform cutoff bound on the temporary product-regular locus used by
the direct Watson limit.  The final identity removes this `A`-regularity by
continuity. -/
theorem exists_rightCutoffCoeff_norm_bound (A q : ℂ)
    (hq : chapterDomain q)
    (hA : Chapter01.QGauss.DenominatorAdmissible (A * q) q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N n : ℕ, ‖rightCutoffCoeff A q N n‖ ≤ C := by
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  obtain ⟨Cqi, hCqi⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨DA, hDA0, hDA⟩ :=
    Chapter01.QGauss.exists_shiftedDenominator_inv_norm_bound
      (A * q) q hq hA
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hCq 0)
  have hCqi0 : 0 ≤ Cqi :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCqi 0)
  refine ⟨Cq * Cqi * DA, by positivity, fun N n => ?_⟩
  unfold rightCutoffCoeff
  split_ifs
  · have hparameter :
        A * q ^ (N + 1) = (A * q) * q ^ N := by
      rw [pow_succ']
      ring
    simp only [div_eq_mul_inv, mul_inv, norm_mul]
    rw [hparameter]
    have hden :
        ‖(Upstream.finiteQPoch q q (N - n))⁻¹‖ *
            ‖(Upstream.finiteQPoch ((A * q) * q ^ N) q n)⁻¹‖ ≤
          Cqi * DA :=
      mul_le_mul (hCqi (N - n)) (hDA N n) (norm_nonneg _) hCqi0
    calc
      _ ≤ Cq * (Cqi * DA) :=
        mul_le_mul (hCq N) hden (by positivity) hCq0
      _ = Cq * Cqi * DA := by ring
  · simp only [norm_zero]
    positivity

theorem rightCutoffTerm_tsum_tendsto (A b c q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q)
    (hA : Chapter01.QGauss.DenominatorAdmissible (A * q) q) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, rightCutoffTerm A b c q N n) atTop
      (𝓝 (rightSeries A b c q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_rightCutoffCoeff_norm_bound A q hq hA
  have hbound : Summable (fun n : ℕ => C * ‖rightTerm A b c q n‖) :=
    (rightTerm_summable A b c q hq hb hc).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun n => rightCutoffTerm_tendsto A b c q hq n)
  exact Eventually.of_forall fun N n => by
    rw [rightCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N n) (norm_nonneg _)

end

end RNotes.PartII.Chapter04.Entry_4_2_3


