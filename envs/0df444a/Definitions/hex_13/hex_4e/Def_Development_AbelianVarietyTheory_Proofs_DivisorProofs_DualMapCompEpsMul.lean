-- Prove2me | Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompEpsMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompEpsMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:49.617553+00:00
-- url     : https://prove2.me/theorems/134ee3c3-1167-526c-a287-add761d75944
-- title:
--   Dual Map Comp Eps Mul
-- statement:
--   Definitions and structural lemmas for Dual Map Comp Eps Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMapCompEpsMul.lean

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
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
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.EigWhole
section General
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β}
end General
end GlobalTheory.EigWhole
end


