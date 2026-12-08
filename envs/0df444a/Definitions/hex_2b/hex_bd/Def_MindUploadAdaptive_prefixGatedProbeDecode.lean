-- Prove2me | Definitions.hex_2b.hex_bd.Def_MindUploadAdaptive_prefixGatedProbeDecode
-- name    : MindUploadAdaptive_prefixGatedProbeDecode
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-08T22:43:25.638981+00:00
-- url     : https://prove2.me/theorems/2bbd8971-503c-5ee8-9788-c9e9755d9752
-- title:
--   Prefix-gated probe and adaptive decoder for binary words
-- statement:
--   For a binary word $x$ and a binary prefix $q$, the probe returns the bit of $x$ immediately following $q$ when $q$ is a prefix of $x$, and returns $0$ otherwise.
--
--   The decoder for a target length $d$ repeatedly queries the prefix recovered so far: the empty-prefixed probe returns the first bit, the decoder prepends that bit to the next query, and it recurses on the remaining length. These two operations formalise a deterministic identification benchmark in which adaptive queries recover a hidden word while fixed query sets must contain every shorter prefix to distinguish all words.
-- source:
--   mind-upload.com Research guide, Six experiments built from the literature, item 3 (R05-R06): select interventions at which candidate rules make different predictions, https://mind-upload.com/action.html

import Mathlib.Data.List.Basic

namespace MindUploadAdaptive

/-- Prefix-gated probe: `probe x q` returns the bit of `x` following the prefix `q` when `q` is a prefix of `x`, and returns `false` otherwise. -/
def probe : List Bool → List Bool → Bool
  | [], _ => false
  | b :: _, [] => b
  | b :: xs, a :: q => if b = a then probe xs q else false

/-- Adaptive decoder: reads the next bit by probing the prefix recovered so far, and recurses on the remaining length. -/
def decode : ℕ → (List Bool → Bool) → List Bool
  | 0, _ => []
  | d+1, obs =>
    let b := obs []
    b :: decode d (fun q => obs (b :: q))

end MindUploadAdaptive


