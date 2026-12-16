-- Prove2me | Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:28:09.006144+00:00
-- url     : https://prove2.me/theorems/35228cdf-9146-5cf4-9749-8f6e18082ac8
-- title:
--   Exists Descending Letter Chain
-- statement:
--   Definitions and structural lemmas for Exists Descending Letter Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDescendingLetterChain.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.Proof.exists_descending_letter_chain
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
end GlobalTheory.Proof.exists_descending_letter_chain


