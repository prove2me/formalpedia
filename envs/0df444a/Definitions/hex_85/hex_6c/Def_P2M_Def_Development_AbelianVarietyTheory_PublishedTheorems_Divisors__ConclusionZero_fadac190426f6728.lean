-- Prove2me | Definitions.hex_85.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionZero_fadac190426f6728
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionZero_fadac190426f6728
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:00.010468+00:00
-- url     : https://prove2.me/theorems/856ce36b-af52-51cb-a385-e4412301461e
-- title:
--   Conclusion Zero
-- statement:
--   Definitions and structural lemmas for Conclusion Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionZero.lean

import Mathlib
import Definitions.hex_55.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
import Definitions.hex_cf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstTermThetaHeckeIsotropic
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelCenterEquivariant
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.Core.Rk.SW (sch)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AnisoStdModel
open GlobalTheory.StdUnn GlobalTheory.RegSch GlobalTheory.Published
variable {D : D7} {n : ℕ}
end GlobalTheory.AnisoStdModel
end


