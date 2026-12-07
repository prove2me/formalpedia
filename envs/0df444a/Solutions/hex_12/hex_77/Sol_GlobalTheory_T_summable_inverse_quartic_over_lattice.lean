-- Prove2me | solution 1 for GlobalTheory.T.summable_inverse_quartic_over_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:49.529967+00:00
-- url     : https://prove2.me/submissions/e4f3e82b-2926-4608-97b1-b54b8a26c1ae

import Mathlib
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLatticeStatement
import Theorems.hex_1a.hex_5f.Thm_GlobalTheory_CompanionTheory_LatticeSum_summable_inv_one_add_norm_pow_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ N : ℕ, N ≠ 0 →
  Summable (fun ξ : {ξ : K // ∃ a : 𝓞 K, (N : K) * ξ = a} => ((1 + ‖embC K ξ.1‖) ^ 4)⁻¹) := by
  first | exact @GlobalTheory.CompanionTheory.LatticeSum.summable_inv_one_add_norm_pow_four | exact GlobalTheory.CompanionTheory.LatticeSum.summable_inv_one_add_norm_pow_four | (intros; apply GlobalTheory.CompanionTheory.LatticeSum.summable_inv_one_add_norm_pow_four <;> assumption)
end _root_.GlobalTheory.T
