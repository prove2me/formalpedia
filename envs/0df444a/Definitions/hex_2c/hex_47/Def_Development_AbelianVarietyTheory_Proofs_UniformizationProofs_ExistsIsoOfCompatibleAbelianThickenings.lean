-- Prove2me | Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:41.894804+00:00
-- url     : https://prove2.me/theorems/2c47cce3-dba1-5b5d-8ffd-b369da4b1cb6
-- title:
--   Exists Iso Of Compatible Abelian Thickenings
-- statement:
--   Definitions and structural lemmas for Exists Iso Of Compatible Abelian Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfCompatibleAbelianThickenings.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
section General
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}
def Rel {T : ℕ → Scheme.{0}} (g : ∀ e, T e ⟶ X) (g' : ∀ e, T e ⟶ X')
    (v : ∀ e, LB.Iso (L'.pull (g' e)) (L.pull (g e))) {n : ℕ} (a : H0 L' n) (b : H0 L n) : Prop :=
  ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ T e) (z : Z) (j : L.ι) (j' : L'.ι), g e (r z) ∈ L.U j → g' e (r z) ∈ L'.U j' →
    vl b (r ≫ g e) z (fun _ => j) = (gw (v e) r z j (fun _ => j')).val ^ n * vl a (r ≫ g' e) z (fun _ => j')
end General
section Thick
variable {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R]
variable [IsNoetherianRing R]
end Thick
end GlobalTheory.Algebraise


