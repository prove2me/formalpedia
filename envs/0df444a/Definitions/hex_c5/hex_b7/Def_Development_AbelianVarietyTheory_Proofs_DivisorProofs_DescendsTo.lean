-- Prove2me | Definitions.hex_c5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendsTo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendsTo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:03:11.010237+00:00
-- url     : https://prove2.me/theorems/c5b7c76f-9384-54a6-ab63-16f659e10d69
-- title:
--   Descends To
-- statement:
--   Definitions and structural lemmas for Descends To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendsTo.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_1b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullByCompAlt
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PlaceModel
def DescendsTo {R₀ R : Type} [CommRing R₀] [CommRing R] (ic : R₀ →+* R) (j : R →+* Qb) {G₀ H₀ : Over (Sp R₀)}
    [GrpObj G₀] [GrpObj H₀] {GQ HQ : Over (Sp Qb)} [GrpObj GQ] [GrpObj HQ] (gQ : GQ.left ⟶ G₀.left)
    (hQ : HQ.left ⟶ H₀.left) (f : GQ ⟶ HQ) : Prop :=
  ∀ (G H : Over (Sp R)) [GrpObj G] [GrpObj H] (g : G.left ⟶ G₀.left) (h : H.left ⟶ H₀.left) (pG : GQ.left ⟶ G.left)
    (pH : HQ.left ⟶ H.left), IsGrpPullback G G₀ (spMap ic) g → IsGrpPullback H H₀ (spMap ic) h →
    IsGrpPullback GQ G (spMap j) pG → IsGrpPullback HQ H (spMap j) pH → pG ≫ g = gQ → pH ≫ h = hQ →
    ∃ F : G ⟶ H, f.left ≫ pH = pG ≫ F.left
end GlobalTheory.PlaceModel


