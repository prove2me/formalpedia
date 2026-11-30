-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.relation_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:27.180884+00:00
-- url     : https://prove2.me/submissions/780ed0d9-f388-4bc4-b041-30d1e7a9c537

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution {R V V' I κ : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (B : Module.Basis κ R V) (B' : Module.Basis κ R V') {t : I → V} {t' : I → V'} {u : I → Rˣ} {σ : I → κ}
    (h : ∀ a, t a = u a • B (σ a)) (h' : ∀ a, t' a = u a • B' (σ a)) (F : Finset I) (l : I → R) :
    ∑ a ∈ F, l a • t a = 0 ↔ ∑ a ∈ F, l a • t' a = 0 := by
  have q : ∀ a, B.equiv B' (Equiv.refl _) (t a) = t' a := fun a => by
    rw [h, h', Units.smul_def, Units.smul_def, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply]
  rw [← (B.equiv B' (Equiv.refl _)).map_eq_zero_iff, map_sum]
  simp only [map_smul, q]
end GlobalTheory.ThetaCoord
