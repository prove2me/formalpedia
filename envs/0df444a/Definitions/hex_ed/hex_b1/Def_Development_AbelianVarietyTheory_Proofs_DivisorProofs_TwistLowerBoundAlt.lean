-- Prove2me | Definitions.hex_ed.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLowerBoundAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLowerBoundAlt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T09:59:12.937157+00:00
-- url     : https://prove2.me/theorems/edb13302-4efa-573b-8839-61e8df77454d
-- title:
--   Twist Lower Bound Alt
-- statement:
--   Definitions and structural lemmas for Twist Lower Bound Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLowerBoundAlt.lean

import Mathlib
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesRatOfSeriesRatS
import Definitions.hex_a2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealizationEmbeddingCompatibleStatement
import Definitions.hex_60.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientLatticeSpanStatement
import Definitions.hex_0b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedEmbeddingCompatibilityRowsStatement
import Definitions.hex_eb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingScalarsIntegralStatement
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
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open Formalism.IndefR.FWT GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt eExt incl)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigOn.Exp
end GlobalTheory.BigOn.Exp


