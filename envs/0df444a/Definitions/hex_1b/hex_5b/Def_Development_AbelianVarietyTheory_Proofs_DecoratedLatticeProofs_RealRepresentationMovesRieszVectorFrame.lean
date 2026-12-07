-- Prove2me | Definitions.hex_1b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealRepresentationMovesRieszVectorFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealRepresentationMovesRieszVectorFrame
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:40:15.424339+00:00
-- url     : https://prove2.me/theorems/1b5b3e68-6762-523f-8587-c85be8ca6b5b
-- title:
--   Real Representation Moves Riesz Vector Frame
-- statement:
--   Definitions and structural lemmas for Real Representation Moves Riesz Vector Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealRepresentationMovesRieszVectorFrame.lean

import Mathlib
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicPointInfiniteMatricesEqOneOfFinite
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Mi
end GlobalTheory.Core.Mi


