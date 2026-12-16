-- Prove2me | Definitions.hex_71.hex_93.Def_RNotes_PartII_Chapter05_Entry_5_4_4_QGauss
-- name    : RNotes_PartII_Chapter05_Entry_5_4_4_QGauss
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:06:06.593437+00:00
-- url     : https://prove2.me/theorems/7193fb4a-ec59-5561-a1db-20ce1f450720
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_4_QGauss
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_4_QGauss` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_4_QGauss of the rnote repository at ff7e780a.

import Definitions.hex_e9.hex_88.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Regrouping
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.4: the inner q-Gauss evaluation

This module proves equation (5.4.10).  Reciprocal q-Gauss parameters are used
only on the punctured disk; the zero nome is evaluated directly.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_4

open RNotes

noncomputable section

/-- The fixed-`j` inner summand in equation (5.4.9). -/
noncomputable def adjacentInnerTerm (q : ℂ) (j N : ℕ) : ℂ :=
  q ^ N * adjacentGaussianKernel q N j /
    Upstream.finiteQPoch (-q) q (2 * N + 1)

noncomputable def adjacentInnerSeries (q : ℂ) (j : ℕ) : ℂ :=
  ∑' N : ℕ, adjacentInnerTerm q j N

private noncomputable def gaussLower (q : ℂ) (j : ℕ) : ℂ :=
  q ^ (4 * j + 4)

private noncomputable def gaussReciprocalU (q : ℂ) (j : ℕ) : ℂ :=
  (q ^ (2 * j + 1))⁻¹

private noncomputable def gaussReciprocalV (q : ℂ) (j : ℕ) : ℂ :=
  (q ^ (2 * j + 2))⁻¹

private noncomputable def gaussTerm (q : ℂ) (j n : ℕ) : ℂ :=
  Chapter01.QGauss.term
    (gaussLower q j) (gaussReciprocalU q j)
    (gaussReciprocalV q j) (q ^ 2) n

private noncomputable def gaussSeries (q : ℂ) (j : ℕ) : ℂ :=
  Chapter01.QGauss.series
    (gaussLower q j) (gaussReciprocalU q j)
    (gaussReciprocalV q j) (q ^ 2)

private noncomputable def gaussPrefactor (q : ℂ) (j : ℕ) : ℂ :=
  q ^ j * Upstream.finiteQPoch q q (2 * j + 1) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * j + 1)

@[simp] theorem adjacentInnerTerm_eq_zero_of_lt
    (q : ℂ) (j N : ℕ) (hN : N < j) :
    adjacentInnerTerm q j N = 0 := by
  simp [adjacentInnerTerm, adjacentGaussianKernel_zero_of_lt q N j hN]

/-- Denominator-cleared form of the finite Gaussian bracket in (5.4.10). -/
theorem adjacentGaussianKernel_mul_euler
    (q : ℂ) (N j : ℕ) (hj : j ≤ N) :
    adjacentGaussianKernel q N j *
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1)) =
      (1 - q ^ (2 * j + 1)) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
          (1 + q ^ (2 * N + 1)) := by
  by_cases hdiag : j = N
  · subst j
    rw [adjacentGaussianKernel_diag]
    have hsucc := Upstream.finiteQPoch_succ (q ^ 2) (q ^ 2) (2 * N)
    have hadd : N + N + 1 = 2 * N + 1 := by omega
    rw [Nat.sub_self, hadd, hsucc]
    rw [Upstream.finiteQPoch_zero]
    simp only [one_mul]
    have hpow : (q ^ 2) ^ (2 * N) = q ^ (4 * N) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hpow]
    have hdiagPow :
        q ^ 2 * q ^ (4 * N) = q ^ (2 * N + 1) * q ^ (2 * N + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hdiagPow]
    ring
  · have hjlt : j < N := lt_of_le_of_ne hj hdiag
    have hgj := Upstream.gaussianBinomial_mul_finiteQPochhammer
      (q ^ 2) (2 * N) (N + j) (by omega)
    have hgj1 := Upstream.gaussianBinomial_mul_finiteQPochhammer
      (q ^ 2) (2 * N) (N + j + 1) (by omega)
    have hcomp : 2 * N - (N + j) = N - j := by omega
    have hcomp1 : 2 * N - (N + j + 1) = N - j - 1 := by omega
    rw [hcomp] at hgj
    rw [hcomp1] at hgj1
    have hhammer (k : ℕ) :
        Upstream.finiteQPochhammer (q ^ 2) k =
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) k := by
      simpa only using
        (RNotesQseries.qPoch_q_eq_qPochhammer (q ^ 2) k).symm
    simp only [hhammer] at hgj hgj1
    have hleftSucc := Upstream.finiteQPoch_succ
      (q ^ 2) (q ^ 2) (N - j - 1)
    have hrightSucc := Upstream.finiteQPoch_succ
      (q ^ 2) (q ^ 2) (N + j)
    have hleftIndex : N - j - 1 + 1 = N - j := by omega
    have hrightIndex : N + j + 1 = (N + j) + 1 := by omega
    rw [hleftIndex] at hleftSucc
    rw [hrightIndex] at hrightSucc
    have hleftPow :
        q ^ 2 * (q ^ 2) ^ (N - j - 1) = q ^ (2 * (N - j)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hrightPow :
        q ^ 2 * (q ^ 2) ^ (N + j) = q ^ (2 * (N + j + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hleftPow] at hleftSucc
    rw [hrightPow] at hrightSucc
    have hfirst :
        Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1) =
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
            (1 - q ^ (2 * (N + j + 1))) := by
      rw [hrightSucc]
      calc
        _ =
            (Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j) *
                Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j) *
                Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j)) *
              (1 - q ^ (2 * (N + j + 1))) := by ring
        _ = _ := by rw [hgj]
    have hsecond :
        Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j + 1) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1) =
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
            (1 - q ^ (2 * (N - j))) := by
      rw [hleftSucc]
      calc
        _ =
            (Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j + 1) *
                Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1) *
                Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j - 1)) *
              (1 - q ^ (2 * (N - j))) := by ring
        _ = _ := by rw [hgj1]
    have hpowA :
        q ^ (2 * (N + j + 1)) =
          q ^ (2 * j + 1) * q ^ (2 * N + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpowB :
        q ^ (2 * j + 1) * q ^ (2 * (N - j)) = q ^ (2 * N + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hfactor :
        (1 - q ^ (2 * (N + j + 1))) -
            q ^ (2 * j + 1) * (1 - q ^ (2 * (N - j))) =
          (1 - q ^ (2 * j + 1)) * (1 + q ^ (2 * N + 1)) := by
      rw [hpowA, mul_sub, hpowB]
      ring
    unfold adjacentGaussianKernel centeredGaussianCoefficient
    calc
      (Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j) -
            q ^ (2 * j + 1) *
              Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + (j + 1))) *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1)) =
        (Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1)) -
          q ^ (2 * j + 1) *
            (Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j + 1) *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1)) := by
        ring
      _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
            (1 - q ^ (2 * (N + j + 1))) -
          q ^ (2 * j + 1) *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
              (1 - q ^ (2 * (N - j)))) := by
        rw [hfirst, hsecond]
      _ = (1 - q ^ (2 * j + 1)) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
            (1 + q ^ (2 * N + 1)) := by
        calc
          _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
              ((1 - q ^ (2 * (N + j + 1))) -
                q ^ (2 * j + 1) * (1 - q ^ (2 * (N - j)))) := by ring
          _ = _ := by rw [hfactor]; ring

/-- Quotient form of the fixed-outer-index reduction in the source proof. -/
theorem adjacentInnerTerm_eq_reduced
    (q : ℂ) (hq : ‖q‖ < 1) (j N : ℕ) (hj : j ≤ N) :
    adjacentInnerTerm q j N =
      (1 - q ^ (2 * j + 1)) *
        Upstream.finiteQPoch q q (2 * N) * q ^ N /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hleft := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (N - j)
  have hright := finiteEulerPochhammer_ne_zero
    (q ^ 2) hq2 (N + j + 1)
  have hneg :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by simpa using hq) hq (2 * N + 1)
  have hbracket := adjacentGaussianKernel_mul_euler q N j hj
  have hpair := Chapter01.Entry_1_5_3.finiteSignPair_split q (2 * N)
  have hsucc := Upstream.finiteQPoch_succ (-q) q (2 * N)
  have hsign : 1 - -q * q ^ (2 * N) = 1 + q ^ (2 * N + 1) := by
    rw [pow_succ']
    ring
  rw [hsign] at hsucc
  unfold adjacentInnerTerm
  field_simp [hleft, hright, hneg]
  calc
    q ^ N * adjacentGaussianKernel q N j *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1) =
        q ^ N *
          (adjacentGaussianKernel q N j *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - j) *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + j + 1))) := by ring
    _ = q ^ N *
        ((1 - q ^ (2 * j + 1)) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
            (1 + q ^ (2 * N + 1))) := by rw [hbracket]
    _ = q ^ N * Upstream.finiteQPoch (-q) q (2 * N + 1) *
          (1 - q ^ (2 * j + 1)) *
            Upstream.finiteQPoch q q (2 * N) := by
      rw [hpair, hsucc]
      ring

private theorem gauss_parameter_product
    (q : ℂ) (j : ℕ) (hq0 : q ≠ 0) :
    gaussLower q j * gaussReciprocalU q j * gaussReciprocalV q j = q := by
  dsimp [gaussLower, gaussReciprocalU, gaussReciprocalV]
  field_simp [pow_ne_zero _ hq0]
  rw [show 4 * j + 4 = (2 * j + 1) + (2 * j + 2) + 1 by omega,
    pow_add, pow_add]
  simp

/-- After shifting `N=j+n`, the source summand is a fixed prefactor times
the q-Gauss summand. -/
private theorem adjacentInnerTerm_add_eq_prefactor_mul_gaussTerm
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j n : ℕ) :
    adjacentInnerTerm q j (n + j) =
      gaussPrefactor q j * gaussTerm q j n := by
  rw [adjacentInnerTerm_eq_reduced q hq j (n + j) (by omega)]
  rw [show 2 * (n + j) = 2 * j + 2 * n by omega,
    show n + j - j = n by omega,
    show n + j + j + 1 = 2 * j + 1 + n by omega]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hQn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hQtail := finiteEulerPochhammer_ne_zero
    (q ^ 2) hq2 (2 * j + 1 + n)
  have hQprefix := finiteEulerPochhammer_ne_zero
    (q ^ 2) hq2 (2 * j + 1)
  have hLowerNorm : ‖q ^ (4 * j + 4)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hLower :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ (4 * j + 4)) (q ^ 2) hLowerNorm hq2 n
  have harg := gauss_parameter_product q j hq0
  have hupperU : 1 / gaussReciprocalU q j = q ^ (2 * j + 1) := by
    simp [gaussReciprocalU]
  have hupperV : 1 / gaussReciprocalV q j = q ^ (2 * j + 2) := by
    simp [gaussReciprocalV]
  have hsplitQ := finiteQPoch_add
    (q ^ 2) (q ^ 2) (2 * j + 1) n
  have hsplitq := finiteQPoch_add q q (2 * j) (2 * n)
  have hparity := finiteQPoch_even_odd (q ^ (2 * j + 1)) q n
  have hQhead := Upstream.finiteQPoch_succ (q ^ 2) (q ^ 2) (2 * j)
  have hshiftQ :
      q ^ 2 * (q ^ 2) ^ (2 * j + 1) = q ^ (4 * j + 4) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hshiftq : q * q ^ (2 * j) = q ^ (2 * j + 1) := by
    rw [pow_succ']
  have hshiftq2 : q * q ^ (2 * j) = q ^ (2 * j + 1) := hshiftq
  have hparityShift : q ^ (2 * j + 1) * q = q ^ (2 * j + 2) := by
    rw [← pow_succ]
  have hQheadPow :
      q ^ 2 * (q ^ 2) ^ (2 * j) = q ^ (4 * j + 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hqpow : q ^ (n + j) = q ^ n * q ^ j := by rw [pow_add]
  unfold gaussPrefactor gaussTerm
  rw [Chapter01.QGauss.term, hupperU, hupperV, harg]
  dsimp [gaussLower]
  rw [hsplitQ, hshiftQ, hsplitq, hshiftq2, hparity, hparityShift,
    hQhead, hQheadPow, hqpow]
  field_simp [hQn, hQtail, hQprefix, hLower]

private theorem gauss_sourceDomain
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    Chapter01.QGauss.sourceDomain
      (gaussLower q j) (gaussReciprocalU q j)
      (gaussReciprocalV q j) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine ⟨hq2, ?_, ?_⟩
  · rw [gauss_parameter_product q j hq0]
    exact hq
  · exact mul_ne_zero
      (inv_ne_zero (pow_ne_zero _ hq0))
      (inv_ne_zero (pow_ne_zero _ hq0))

private theorem gauss_denominatorAdmissible
    (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    Chapter01.QGauss.DenominatorAdmissible (gaussLower q j) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hLower : ‖gaussLower q j‖ < 1 := by
    rw [gaussLower, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (gaussLower q j) (q ^ 2) hLower hq2 n

private theorem gaussTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    Summable (gaussTerm q j) := by
  exact Chapter01.QGauss.seriesSummable
    (gaussLower q j) (gaussReciprocalU q j)
    (gaussReciprocalV q j) (q ^ 2)
    (gauss_sourceDomain q hq hq0 j)
    (gauss_denominatorAdmissible q hq j)

/-- Absolute summability of the original fixed-`j` inner series. -/
theorem adjacentInnerTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    Summable (adjacentInnerTerm q j) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro N hN
    have hN0 : N ≠ 0 := by simpa using hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    simp [adjacentInnerTerm]
  · have hshift :
        Summable (fun n : ℕ => adjacentInnerTerm q j (n + j)) := by
      have hg := (gaussTerm_summable q hq hq0 j).mul_left
        (gaussPrefactor q j)
      exact hg.congr fun n =>
        (adjacentInnerTerm_add_eq_prefactor_mul_gaussTerm
          q hq hq0 j n).symm
    simpa [Nat.add_comm] using (summable_nat_add_iff j).1 hshift

private theorem adjacentInnerSeries_eq_shifted
    (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    adjacentInnerSeries q j =
      ∑' n : ℕ, adjacentInnerTerm q j (n + j) := by
  have hs := adjacentInnerTerm_summable q hq j
  have hsplit := hs.sum_add_tsum_nat_add j
  have hprefix :
      (∑ N ∈ Finset.range j, adjacentInnerTerm q j N) = 0 := by
    apply Finset.sum_eq_zero
    intro N hN
    exact adjacentInnerTerm_eq_zero_of_lt q j N (Finset.mem_range.mp hN)
  rw [hprefix, zero_add] at hsplit
  unfold adjacentInnerSeries
  exact hsplit.symm

private theorem gauss_parameter_ac
    (q : ℂ) (j : ℕ) (hq0 : q ≠ 0) :
    gaussLower q j * gaussReciprocalV q j = q ^ (2 * j + 2) := by
  dsimp [gaussLower, gaussReciprocalV]
  field_simp [pow_ne_zero _ hq0]
  rw [show 4 * j + 4 = (2 * j + 2) + (2 * j + 2) by omega,
    pow_add]
  rw [pow_two]

private theorem gauss_parameter_ab
    (q : ℂ) (j : ℕ) (hq0 : q ≠ 0) :
    gaussLower q j * gaussReciprocalU q j = q ^ (2 * j + 3) := by
  dsimp [gaussLower, gaussReciprocalU]
  field_simp [pow_ne_zero _ hq0]
  rw [show 4 * j + 4 = (2 * j + 1) + (2 * j + 3) by omega,
    pow_add]

private theorem gaussSeries_crossMultiplied
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    qPochhammerInfinity (q ^ (2 * j + 2)) (q ^ 2) *
        qPochhammerInfinity (q ^ (2 * j + 3)) (q ^ 2) =
      qPochhammerInfinity (q ^ (4 * j + 4)) (q ^ 2) *
        qPochhammerInfinity q (q ^ 2) * gaussSeries q j := by
  have hcross := Chapter01.QGauss.crossMultiplied
    (gaussLower q j) (gaussReciprocalU q j)
    (gaussReciprocalV q j) (q ^ 2)
    (gauss_sourceDomain q hq hq0 j)
    (gauss_denominatorAdmissible q hq j)
  rw [Chapter01.QGauss.crossMultipliedStatement,
    gauss_parameter_product q j hq0,
    gauss_parameter_ac q j hq0,
    gauss_parameter_ab q j hq0] at hcross
  simpa [gaussSeries, gaussLower] using hcross

/-- Division-free balance between the finite prefactor and the q-Gauss
infinite-product quotient. -/
theorem finiteInfiniteProduct_balance
    (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    Upstream.finiteQPoch q q (2 * j + 1) *
        (qPochhammerInfinity (q ^ (2 * j + 2)) (q ^ 2) *
          qPochhammerInfinity (q ^ (2 * j + 3)) (q ^ 2)) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * j + 1) *
        (qPochhammerInfinity (q ^ (4 * j + 4)) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqSplit := qPochhammerInfinity_eq_finite_mul_shift
    q q hq (2 * j + 1)
  have hQSplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) (q ^ 2) hq2 (2 * j + 1)
  have htailParity := qPochhammerInfinity_even_odd
    (q ^ (2 * j + 2)) q hq
  have hglobalParity := qPochhammerInfinity_even_odd q q hq
  have hqTail : q * q ^ (2 * j + 1) = q ^ (2 * j + 2) := by
    calc
      q * q ^ (2 * j + 1) = q ^ (2 * j + 1 + 1) :=
        (pow_succ' q (2 * j + 1)).symm
      _ = q ^ (2 * j + 2) := by congr 1
  have htailOdd : q ^ (2 * j + 2) * q = q ^ (2 * j + 3) := by
    rw [← pow_succ]
  have hQTail :
      q ^ 2 * (q ^ 2) ^ (2 * j + 1) = q ^ (4 * j + 4) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hqTail] at hqSplit
  rw [htailOdd] at htailParity
  rw [hQTail] at hQSplit
  have hqq : q * q = q ^ 2 := by ring
  rw [hqq] at hglobalParity
  calc
    Upstream.finiteQPoch q q (2 * j + 1) *
          (qPochhammerInfinity (q ^ (2 * j + 2)) (q ^ 2) *
            qPochhammerInfinity (q ^ (2 * j + 3)) (q ^ 2)) =
        qPochhammerInfinity q q := by rw [← htailParity, ← hqSplit]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2) := by
      rw [hglobalParity]
      ring
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * j + 1) *
          (qPochhammerInfinity (q ^ (4 * j + 4)) (q ^ 2) *
            qPochhammerInfinity q (q ^ 2)) := by
      rw [hQSplit]
      ring

private theorem gaussPrefactor_mul_gaussSeries
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    gaussPrefactor q j * gaussSeries q j = q ^ j := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfiniteQ := finiteEulerPochhammer_ne_zero
    (q ^ 2) hq2 (2 * j + 1)
  have hW : ‖q ^ (4 * j + 4)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hWInf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ (4 * j + 4)) (q ^ 2) hW hq2
  have hOddInf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hq2
  have hdenInf := mul_ne_zero hWInf hOddInf
  have hcross := gaussSeries_crossMultiplied q hq hq0 j
  have hbalance := finiteInfiniteProduct_balance q hq j
  apply mul_right_cancel₀ hdenInf
  rw [show
    (gaussPrefactor q j * gaussSeries q j) *
        (qPochhammerInfinity (q ^ (4 * j + 4)) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2)) =
      gaussPrefactor q j *
        ((qPochhammerInfinity (q ^ (4 * j + 4)) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2)) * gaussSeries q j) by ring]
  rw [← hcross]
  unfold gaussPrefactor
  field_simp [hfiniteQ]
  simpa [hq0, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun z : ℂ => q ^ j * z) hbalance

private theorem adjacentInnerSeries_zero (j : ℕ) :
    adjacentInnerSeries 0 j = (0 : ℂ) ^ j := by
  rw [adjacentInnerSeries, tsum_eq_single 0]
  · cases j with
    | zero => simp [adjacentInnerTerm]
    | succ j =>
        simp [adjacentInnerTerm]
  · intro N hN
    cases N with
    | zero => exact (hN rfl).elim
    | succ N => simp [adjacentInnerTerm]

/-- Andrews--Berndt Part II, equation (5.4.10). -/
theorem equation_5_4_10 (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    adjacentInnerSeries q j = q ^ j := by
  by_cases hq0 : q = 0
  · subst q
    exact adjacentInnerSeries_zero j
  · calc
      adjacentInnerSeries q j =
          ∑' n : ℕ, adjacentInnerTerm q j (n + j) :=
        adjacentInnerSeries_eq_shifted q hq j
      _ = ∑' n : ℕ, gaussPrefactor q j * gaussTerm q j n := by
        apply tsum_congr
        exact adjacentInnerTerm_add_eq_prefactor_mul_gaussTerm q hq hq0 j
      _ = gaussPrefactor q j * gaussSeries q j := by
        simp only [gaussSeries, gaussTerm, Chapter01.QGauss.series,
          tsum_mul_left]
      _ = q ^ j := gaussPrefactor_mul_gaussSeries q hq hq0 j

end

end RNotes.PartII.Chapter05.Entry_5_4_4


