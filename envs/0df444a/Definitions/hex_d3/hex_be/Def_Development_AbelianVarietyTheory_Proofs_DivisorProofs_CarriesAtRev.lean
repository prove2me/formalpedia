-- Prove2me | Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:22.311596+00:00
-- url     : https://prove2.me/theorems/d3bee87f-0506-521c-8448-0a27c284508c
-- title:
--   Carries At Rev
-- statement:
--   Definitions and structural lemmas for Carries At Rev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CarriesAtRev.lean

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PullDegSymm
section Bundle
variable {X X' Y : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
theorem base_cancel {G : X ⟶ X'} (h : G ≫ F = 𝟙 X) (x : X) : F (G x) = x := by
  have := congrArg (fun f : X ⟶ X => f x) h
  exact this
theorem le_rev {G : X ⟶ X'} (h : G ≫ F = 𝟙 X) (p : (LB.div (L'.pull G) L).ι) :
    (LB.div (L'.pull G) L).U p ≤ G ⁻¹ᵁ ((L.pull F).U (fun _ => p.2) ⊓ L'.U (p.1 PUnit.unit)) :=
  fun x hx => ⟨mem_pull.2 (by rw [base_cancel h]; exact hx.2), mem_pull.1 hx.1⟩
def revIso (w : LB.Iso L' (L.pull F)) (G : X ⟶ X') (h : G ≫ F = 𝟙 X) : LB.Iso L (L'.pull G) :=
  ⟨fun p => (res (le_rev h p) (pullU G _ (w.s (fun _ => p.2, p.1 PUnit.unit))))⁻¹⟩
end Bundle
section Grp
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}
theorem specOf_id' : GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) = 𝟙 _ := Spec.map_id _
instance isIso_F (p : PullIdent (RingHom.id R) D D') : IsIso p.F := by
  have : IsIso (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) := by rw [specOf_id']; infer_instance
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) p.cart.flip this
abbrev Finv (p : PullIdent (RingHom.id R) D D') : D.P.A.left ⟶ D'.P.A.left := inv p.F
theorem Finv_F (p : PullIdent (RingHom.id R) D D') : Finv p ≫ p.F = 𝟙 _ := IsIso.inv_hom_id _
theorem cart' (p : PullIdent (RingHom.id R) D D') :
    IsPullback (Finv p) D.P.A.hom D'.P.A.hom (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) := by
  have : IsIso (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) := by rw [specOf_id']; infer_instance
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  have w := p.cart.w
  rw [specOf_id', Category.comp_id] at w
  rw [IsIso.inv_comp_eq, specOf_id', Category.comp_id, w]
theorem F_one' (p : PullIdent (RingHom.id R) D D') :
    eSec D.P.A ≫ Finv p = GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D'.P.A := by
  have e := p.F_one
  rw [specOf_id', Category.id_comp] at e
  rw [specOf_id', Category.id_comp, IsIso.comp_inv_eq, e]
abbrev wInv (p : PullIdent (RingHom.id R) D D') : LB.Iso D.P.L (D'.P.L.pull (Finv p)) :=
  revIso p.w (Finv p) (Finv_F p)
end Grp
end GlobalTheory.PullDegSymm


