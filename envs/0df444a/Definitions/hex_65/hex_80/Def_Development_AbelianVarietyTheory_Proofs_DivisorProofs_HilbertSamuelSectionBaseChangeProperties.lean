-- Prove2me | Definitions.hex_65.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelSectionBaseChangeProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelSectionBaseChangeProperties
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:55:25.278111+00:00
-- url     : https://prove2.me/theorems/65809ce8-3da1-53ff-b53b-43eba850b480
-- title:
--   Hilbert Samuel Section Base Change Properties
-- statement:
--   Definitions and structural lemmas for Hilbert Samuel Section Base Change Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelSectionBaseChangeProperties.lean

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSShort
section Lemmas
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable (E : Type) [Field E] [NumberField E] [Algebra F E]
end Lemmas
end GlobalTheory.HSShort


