-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeChoice.exists_ceil_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:25.274579+00:00
-- url     : https://prove2.me/submissions/15d67679-07ce-434d-a6f3-9289a7970e74

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtension
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeChoice
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.LatticeChoice
theorem _root_.solution (f : ℕ) (hf : 0 < f) (a : ℤ) :
    ∃ n : ℤ, a ≤ (f : ℤ) * n ∧ (f : ℤ) * (n - 1) < a := by
  have hf' : (0 : ℤ) < f := by exact_mod_cast hf
  have h1 := Int.emod_add_mul_ediv (-a) (f : ℤ)
  have h2 := Int.emod_nonneg (-a) hf'.ne'
  have h3 := Int.emod_lt_of_pos (-a) hf'
  refine ⟨-((-a) / (f : ℤ)), ?_, ?_⟩
  · have : (f : ℤ) * (-((-a) / (f : ℤ))) = -((f : ℤ) * ((-a) / (f : ℤ))) := by ring
    rw [this]; linarith
  · have : (f : ℤ) * (-((-a) / (f : ℤ)) - 1) = -((f : ℤ) * ((-a) / (f : ℤ))) - f := by ring
    rw [this]; linarith
end GlobalTheory.CompanionTheory.LatticeChoice
