-- Prove2me | Definitions.hex_c6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernRootSubstitutionWeightLineBundleEqLinRoot
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernRootSubstitutionWeightLineBundleEqLinRoot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:23:10.148999+00:00
-- url     : https://prove2.me/theorems/c6463569-0099-514d-b5f6-7e6c580eba3b
-- title:
--   Chern Root Substitution Weight Line Bundle Eq Lin Root
-- statement:
--   Definitions and structural lemmas for Chern Root Substitution Weight Line Bundle Eq Lin Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernRootSubstitutionWeightLineBundleEqLinRoot.lean

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
namespace GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.Schubert


