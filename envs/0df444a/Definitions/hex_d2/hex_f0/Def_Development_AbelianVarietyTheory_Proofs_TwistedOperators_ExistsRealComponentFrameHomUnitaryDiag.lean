-- Prove2me | Definitions.hex_d2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealComponentFrameHomUnitaryDiag
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealComponentFrameHomUnitaryDiag
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:16:06.39176+00:00
-- url     : https://prove2.me/theorems/d2f0c45d-3cb1-5862-97fb-efb1f6a8a2ab
-- title:
--   Exists Real Component Frame Hom Unitary Diag
-- statement:
--   Definitions and structural lemmas for Exists Real Component Frame Hom Unitary Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealComponentFrameHomUnitaryDiag.lean

import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FibreAtTau
end GlobalTheory.FibreAtTau


