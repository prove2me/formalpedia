-- Prove2me | Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullPt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullPt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:58:35.186357+00:00
-- url     : https://prove2.me/theorems/ee1eb401-4e84-58ee-b098-f4ff3c2c9eb5
-- title:
--   Is Pull Pt
-- statement:
--   Definitions and structural lemmas for Is Pull Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullPt.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
def IsPullPt {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'}
    (hD : IsPullDeg φ D D') {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left) (ξ : GtPt D T) (ξ' : GtPt D' T') : Prop :=
  ξ'.b.left ≫ hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ) = h ≫ ξ.b.left ∧
  ∀ χ : D'.X, ∃ hψ : ∀ κ : Fin 4,
      DegPre.gtφT D' T' ξ'.b χ κ ≫ hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ) = h ≫ DegPre.gtφT D T ξ.b (hD.xe χ) κ,
    LB.Gen.Maps (LB.linCombIso hD.w _ DegPre.gtε) (ξ'.s χ)
      (GeneratorPullback.pullAlong D.P.L (hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ)) h _ DegPre.gtε _ hψ (ξ.s (hD.xe χ)))
end GlobalTheory.Mum


