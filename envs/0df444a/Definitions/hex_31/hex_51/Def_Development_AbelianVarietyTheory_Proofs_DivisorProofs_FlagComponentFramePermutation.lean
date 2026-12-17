-- Prove2me | Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:53.195008+00:00
-- url     : https://prove2.me/theorems/31516fe8-720a-54de-b98a-6efd58687954
-- title:
--   Flag Component Frame Permutation
-- statement:
--   Definitions and structural lemmas for Flag Component Frame Permutation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentFramePermutation.lean

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_40.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellAtCoordEqInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
namespace GlobalTheory.ShFam.Cell
section Geo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
end Geo
end GlobalTheory.ShFam.Cell


