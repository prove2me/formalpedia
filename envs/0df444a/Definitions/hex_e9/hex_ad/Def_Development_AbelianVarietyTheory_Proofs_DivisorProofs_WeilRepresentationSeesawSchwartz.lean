-- Prove2me | Definitions.hex_e9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSeesawSchwartz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSeesawSchwartz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T22:02:22.835369+00:00
-- url     : https://prove2.me/theorems/e9ada6a0-bd5b-596b-ae6a-ea3daea55b3a
-- title:
--   Weil Representation Seesaw Schwartz
-- statement:
--   Definitions and structural lemmas for Weil Representation Seesaw Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSeesawSchwartz.lean

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_7f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemAndComm
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchACompCoordEq
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SWTrans
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
end GlobalTheory.SWTrans
end


