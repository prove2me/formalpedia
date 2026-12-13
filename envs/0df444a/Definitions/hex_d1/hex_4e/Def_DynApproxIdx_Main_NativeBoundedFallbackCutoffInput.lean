-- Prove2me | Definitions.hex_d1.hex_4e.Def_DynApproxIdx_Main_NativeBoundedFallbackCutoffInput
-- name    : DynApproxIdx_Main_NativeBoundedFallbackCutoffInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T20:48:55.042434+00:00
-- url     : https://prove2.me/theorems/d14e3e7d-9488-5015-80d4-2a3bd8caf049
-- title:
--   Read the cutoff inputs from a bounded fallback query frame
-- statement:
--   Every bounded fallback query frame already contains the mode, text length, and error parameter needed to initialize the mode dependent pattern length cutoff.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete bounded-space query routing for the fixed-scale dynamic index.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

namespace DynApproxIdx.Main.NativeBoundedFallbackCutoffInput
open NativeBoundedFallbackQueryInput (Input)
open NativeQueryPatternCutoff (Input)

def Spec : Prop :=
  ∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : RangeTree.RAM.NatState),
    NativeBoundedFallbackQueryInput.Input R frame a b tmp root inv k n κ P tail s →
    NativeQueryPatternCutoff.Input R n k κ s
end DynApproxIdx.Main.NativeBoundedFallbackCutoffInput


