-- Prove2me | Definitions.hex_13.hex_02.Def_Eden_ExponentSums
-- name    : Eden_ExponentSums
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T14:01:58.689578+00:00
-- url     : https://prove2.me/theorems/13021c51-ba96-47e2-8a81-92dbdfa176e9
-- title:
--   Exponent Sums
-- statement:
--   Definitions and structural lemmas for Exponent Sums, from Matthew J. Colbrook (MColbrook/Eden_conjecture; see pinned Apache-2.0 LICENSE, NOTICE.md, and formalization.yaml)'s pinned Counterexample to the unrestricted form of Eden's conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ExponentSums.lean

import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
set_option autoImplicit true
noncomputable section
open Set
namespace Eden
def supremumExponentSum (c : ℝ) (k : ℕ) : ℝ :=
  sSup ((fun p => spectrumPartialSum (lyapunovExponent c p) k) '' attractor)
end Eden


