-- Prove2me | Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbundleFrameAffineAtlasIsFlagFrameCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbundleFrameAffineAtlasIsFlagFrameCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:49:20.137587+00:00
-- url     : https://prove2.me/theorems/12bcf04b-46ab-590e-ac4a-fd3e3732987c
-- title:
--   Eigenbundle Frame Affine Atlas Is Flag Frame Cover
-- statement:
--   Definitions and structural lemmas for Eigenbundle Frame Affine Atlas Is Flag Frame Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbundleFrameAffineAtlasIsFlagFrameCover.lean

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
namespace GlobalTheory.FlagMod.FieldFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.FlagMod.FieldFlag


