-- Prove2me | Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:37:16.940799+00:00
-- url     : https://prove2.me/theorems/3e1962e7-e962-5aea-a3e2-a8890e3e62b1
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/AbelianHodgeDeRham/Bridge.lean

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace FubiniStudyChowHeightFormula₂.Hdr
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
def formEquiv (s : X ⟶ Sp R) (hcl : ClosedForm s = ⊤) (hinj : Function.Injective (clForm s)) :
    GlobForm s ≃ₗ[R] Hodge1 s :=
  (LinearEquiv.ofTop _ hcl).symm.trans (LinearEquiv.ofInjective (clForm s) hinj)
end FubiniStudyChowHeightFormula₂.Hdr


