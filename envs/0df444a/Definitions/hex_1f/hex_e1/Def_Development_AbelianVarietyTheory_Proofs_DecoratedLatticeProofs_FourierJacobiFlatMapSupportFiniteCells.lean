-- Prove2me | Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiFlatMapSupportFiniteCells
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiFlatMapSupportFiniteCells
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:43:45.029492+00:00
-- url     : https://prove2.me/theorems/1fe1358f-0774-5af7-8775-23609d6e6cb9
-- title:
--   Fourier Jacobi Flat Map Support Finite Cells
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Flat Map Support Finite Cells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiFlatMapSupportFiniteCells.lean

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatColumnMapEqRootExchangeOperatorTranslate
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
namespace GlobalTheory.LocFlat.CellSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.LocFlat.CellSupport
namespace GlobalTheory.LocFlat
open GlobalTheory.LocFlat.CellSupport
end GlobalTheory.LocFlat


