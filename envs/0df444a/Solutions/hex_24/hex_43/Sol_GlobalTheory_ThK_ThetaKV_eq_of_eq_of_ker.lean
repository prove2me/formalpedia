-- Prove2me | solution 1 for GlobalTheory.ThK.ThetaKV.eq_of_eq_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:17:10.064872+00:00
-- url     : https://prove2.me/submissions/16b43103-7a55-4a16-80ae-c08c07cfc6fa

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentListStatement
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConjStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersParabolicInductionStatement
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
import Definitions.hex_6a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactElementInStabilizerStatement
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataExistsBlockSplitting
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ThetaKV
theorem _root_.solution {P V Y : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y]
    [Module ℂ Y] {S N : Submodule ℂ P} {Z : P →ₗ[ℂ] V} (hker : ∀ φ ∈ S, Z φ = 0 → φ ∈ N) {L : P →ₗ[ℂ] Y}
    (hL : N ≤ LinearMap.ker L) {ψ₁ ψ₂ : P} (h₁ : ψ₁ ∈ S) (h₂ : ψ₂ ∈ S) (h : Z ψ₁ = Z ψ₂) : L ψ₁ = L ψ₂ := by
  have h3 := hker (ψ₁ - ψ₂) (S.sub_mem h₁ h₂) (by rw [map_sub, h, sub_self])
  have h4 := hL h3
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
  exact h4
