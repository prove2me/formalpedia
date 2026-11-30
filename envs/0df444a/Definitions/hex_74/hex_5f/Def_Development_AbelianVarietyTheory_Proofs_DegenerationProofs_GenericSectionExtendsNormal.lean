-- Prove2me | Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:59:31.59789+00:00
-- url     : https://prove2.me/theorems/745f682a-01ca-464e-bbea-74a9cdeac52a
-- title:
--   Generic Section Extends Normal
-- statement:
--   Definitions and structural lemmas for Generic Section Extends Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericSectionExtendsNormal.lean

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
abbrev cp (A : Type) [CommRing A] [IsLocalRing A] : Sp A := closedPoint A
def ev (f : Sp A ⟶ X) (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) : Γ(X, U) →+* A :=
  (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom).hom
def toSt (y : Sp A) : A →+* (Sp A).presheaf.stalk y :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (Sp A).presheaf.germ ⊤ y trivial).hom
variable {L : LB X}
theorem le_chart {x : Sp A ⟶ X} {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) :
    ⊤ ≤ x ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => i) := fun _ hy => Set.mem_iInter.2 fun _ => h hy
theorem le_chart' {x : Sp A ⟶ X} {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) :
    ⊤ ≤ (𝟙 (Sp A) : Sp A ⟶ Sp A) ⁻¹ᵁ LB.wchart L (fun _ : PUnit => x) (fun _ => i) :=
  fun _ hy => Set.mem_iInter.2 fun _ => h hy
def sv {d : ℕ} (s : H0 L d) (x : Sp A ⟶ X) {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) : A :=
  ev x _ (le_chart h) (s.f fun _ => i)
def gv {x : Sp A ⟶ X} (e : LB.Gen (L.pull x)) {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) : Aˣ :=
  Units.map (ev (𝟙 (Sp A)) _ (le_chart' h)).toMonoidHom (e.s fun _ => i)
end GlobalTheory.ExtLB


