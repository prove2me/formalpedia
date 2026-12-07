-- Prove2me | Definitions.hex_fa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineVectorsInvertibleOnThetaFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineVectorsInvertibleOnThetaFunctions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:29:13.198712+00:00
-- url     : https://prove2.me/theorems/fa020f0d-18b4-5601-b2eb-b038b77da002
-- title:
--   Linked Line Vectors Invertible On Theta Functions
-- statement:
--   Definitions and structural lemmas for Linked Line Vectors Invertible On Theta Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinkedLineVectorsInvertibleOnThetaFunctions.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijective
import Theorems.hex_ab.hex_99.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SkewGramHalfModule_starAdj_ofAdj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
namespace GlobalTheory.LinkInvTheta
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj starAdj starAdj_ofAdj)
variable {D : D7}
end GlobalTheory.LinkInvTheta
end


