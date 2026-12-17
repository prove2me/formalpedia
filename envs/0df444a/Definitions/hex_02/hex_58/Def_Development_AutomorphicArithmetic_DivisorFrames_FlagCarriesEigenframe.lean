-- Prove2me | Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:00.538271+00:00
-- url     : https://prove2.me/theorems/02587022-8514-5616-9e05-f7105b01f252
-- title:
--   Flag Carries Eigenframe
-- statement:
--   Definitions and structural lemmas for Flag Carries Eigenframe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagCarriesEigenframe.lean

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo
namespace UpperTheory.TriangularFrameMaps
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {φ : c.F →+* R} {x : Sp R ⟶ Z.X}
  {φ' : c.F →+* R'} {x' : Sp R' ⟶ Z.X} {φ'' : c.F →+* R''} {x'' : Sp R'' ⟶ Z.X}
def UT (f g : EigFrame Z φ x) : Prop := ∀ τ, (f.co g τ).BlockTriangular id
end UpperTheory.TriangularFrameMaps


