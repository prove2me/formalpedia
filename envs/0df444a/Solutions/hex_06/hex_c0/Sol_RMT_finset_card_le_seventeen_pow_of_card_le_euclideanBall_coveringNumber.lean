-- Prove2me | solution 1 for RMT.finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:30:29.53307+00:00
-- url     : https://prove2.me/submissions/b5b590ca-30da-4825-bd2e-f1a2cd73b6a7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_9e.hex_2d.Thm_coveringNumber_euclideanBall_le
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {d : ℕ}
    (hd : 0 < d) {t : Finset (EuclideanSpace ℝ (Fin d))}
    (ht :
      (t.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d)))) :
    (t.card : ℝ) ≤ 17 ^ d := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcover_top :
      coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded (by norm_num : 0 < (1 / 8 : ℝ))
      (euclideanBall_totallyBounded (ι := Fin d) 1)
  let hcover_ne_top :
      coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    ne_top_of_lt hcover_top
  have ht_nat :
      t.card ≤
        (coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d)))).untop
          hcover_ne_top := by
    rw [← WithTop.coe_le_coe]
    rw [WithTop.coe_untop]
    exact ht
  have hcover_bound :
      (((coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d)))).untop
          hcover_ne_top : ℕ) : ℝ) ≤ 17 ^ d := by
    have h :=
      coveringNumber_euclideanBall_le (ι := Fin d) (R := 1) (eps := 1 / 8)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 0 < (1 / 8 : ℝ))
    norm_num at h
    simpa [Fintype.card_fin] using h
  have ht_real :
      (t.card : ℝ) ≤
        (((coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d)))).untop
          hcover_ne_top : ℕ) : ℝ) := by
    exact_mod_cast ht_nat
  exact ht_real.trans hcover_bound
end RMT
