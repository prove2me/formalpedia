-- Prove2me | Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:59:30.242015+00:00
-- url     : https://prove2.me/theorems/8e75d477-52f0-59b2-9bc5-5f40b9f44d5e
-- title:
--   Exists Add Char
-- statement:
--   Definitions and structural lemmas for Exists Add Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAddChar.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
section Local
variable {k : Type} [Field k] [ValuativeRel k] {F : Type} [CommRing F]
end Local
section Res
variable {E k : Type} [Field E] [NumberField E]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Res
end GlobalTheory.SymTieExists


