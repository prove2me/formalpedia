-- Prove2me | Definitions.hex_cb.hex_8c.Def_DynApproxIdx_Main_RestrictedToAnchorRAM
-- name    : DynApproxIdx_Main_RestrictedToAnchorRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:49:10.490385+00:00
-- url     : https://prove2.me/theorems/cb8c3da8-049f-5051-9c82-3770f545cf5b
-- title:
--   Derive the anchor RAM transcript from a measured fixed-scale index
-- statement:
--   An exact fixed-scale index with ordinary output-sensitive bounds supplies the open anchor RAM contract for the same program, allowing a constant factor and two extra logarithmic powers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d9.hex_05.Def_DynApproxIdx_Main_ExactFallbackTrace

namespace DynApproxIdx.Main.RestrictedToAnchorRAM

/-- An exact fixed-scale index with the usual output-sensitive time bound already
supplies a valid anchor transcript. Two additional log powers pay for its
record fanout. -/
def Spec : Prop :=
  ∀ (c : ℝ) (e : ℕ) (b : ℝ) (R : DynBrooks.Program) (K : ℝ) (d : ℕ),
    1 < c → RestrictedIndex c e b R K d → FixedScaleAnchorRAM c (e+2) b R (23*K) d
end DynApproxIdx.Main.RestrictedToAnchorRAM


