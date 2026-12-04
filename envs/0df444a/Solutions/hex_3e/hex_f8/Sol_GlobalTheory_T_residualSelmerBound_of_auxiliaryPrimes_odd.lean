-- Prove2me | solution 1 for GlobalTheory.T.residualSelmerBound_of_auxiliaryPrimes_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:51.148481+00:00
-- url     : https://prove2.me/submissions/4b4518c9-6211-43fb-908b-cc84f00cdfce

import Mathlib
import Definitions.hex_fa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOdd
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOddStatement
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_ResSel_OddBound_residual_bound_of_parts
import Theorems.hex_ff.hex_cf.Thm_GlobalTheory_ResSel_residual_bound_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → GreenbergWiles → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), ResidualBoundOddPrimes bkP := by
  first | exact @GlobalTheory.ResSel.residual_bound_of_parts | exact GlobalTheory.ResSel.residual_bound_of_parts | (intros; apply GlobalTheory.ResSel.residual_bound_of_parts <;> assumption)
end _root_.GlobalTheory.T
