-- Prove2me | solution 1 for GlobalTheory.EulerCharH1.eq_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:55.224213+00:00
-- url     : https://prove2.me/submissions/a8fcbd20-428a-4b69-923e-8154b09f57dc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeIndexGrowthStatement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLatticeStatement
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1ReductionIndexBoundDualStatement
import Definitions.hex_54.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeRankGrowthStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_65.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPair
import Theorems.hex_00.hex_26.Thm_GlobalTheory_EulerCharH1_le_of_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.EulerCharH1
namespace GlobalTheory.EulerCharH1
theorem _root_.solution {q a h0 h0' d C1 C2 C3 C4 : ℕ} (X Y H H' : ℕ → ℕ) (hq : 2 ≤ q)
    (hX : ∀ r, q ^ (r * a) ≤ X r ∧ X r ≤ C1 * q ^ (r * a))
    (hY : ∀ r, X r ≤ Y r ∧ Y r ≤ C2 * X r)
    (hE : ∀ r, Y r = H r * H' r * q ^ (r * d))
    (hH : ∀ r, q ^ (r * h0) ≤ H r ∧ H r ≤ C3 * q ^ (r * h0))
    (hH' : ∀ r, q ^ (r * h0') ≤ H' r ∧ H' r ≤ C4 * q ^ (r * h0')) :
    a = h0 + h0' + d := by
  have key : ∀ r : ℕ, q ^ (r * a) ≤ C3 * C4 * q ^ (r * (h0 + h0' + d)) ∧
      q ^ (r * (h0 + h0' + d)) ≤ C2 * C1 * q ^ (r * a) := by
    intro r
    obtain ⟨hX1, hX2⟩ := hX r
    obtain ⟨hY1, hY2⟩ := hY r
    obtain ⟨hH1, hH2⟩ := hH r
    obtain ⟨hH1', hH2'⟩ := hH' r
    have hpow : q ^ (r * (h0 + h0' + d)) = q ^ (r * h0) * q ^ (r * h0') * q ^ (r * d) := by
      rw [← pow_add, ← pow_add]; ring_nf
    constructor
    · calc q ^ (r * a) ≤ X r := hX1
        _ ≤ Y r := hY1
        _ = H r * H' r * q ^ (r * d) := hE r
        _ ≤ (C3 * q ^ (r * h0)) * (C4 * q ^ (r * h0')) * q ^ (r * d) := by
          gcongr
        _ = C3 * C4 * q ^ (r * (h0 + h0' + d)) := by rw [hpow]; ring
    · calc q ^ (r * (h0 + h0' + d)) = q ^ (r * h0) * q ^ (r * h0') * q ^ (r * d) := hpow
        _ ≤ H r * H' r * q ^ (r * d) := by gcongr
        _ = Y r := (hE r).symm
        _ ≤ C2 * X r := hY2
        _ ≤ C2 * (C1 * q ^ (r * a)) := by gcongr
        _ = C2 * C1 * q ^ (r * a) := by ring
  have h1 := le_of_pow_le hq (fun r => (key r).1)
  have h2 := le_of_pow_le hq (fun r => (key r).2)
  omega
end GlobalTheory.EulerCharH1
