-- Prove2me | Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:18:31.658109+00:00
-- url     : https://prove2.me/theorems/73fb9a3c-8a53-4fba-b1d8-fd4d53dceed5
-- title:
--   Lift Three Over Map Comp
-- statement:
--   Definitions and structural lemmas for Lift Three Over Map Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LiftThreeOverMapComp.lean

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_SeparatedSymmetricModel
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UnifPreCompare
section General
variable {X₁ X₂ Y Y₁ Y₂ T : Scheme.{0}} {L : LB X₁} {M : LB X₂} {a : Y ⟶ X₁} {b : Y ⟶ X₂}
  {K : Type} [Fintype K]
def wv (w : LB.Iso (L.pull a) (M.pull b)) {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (p : M.ι) (q : L.ι) :
    (Z.presheaf.stalk z)ˣ := gw w r z p (fun _ => q)
def Carries (w : LB.Iso (L.pull a) (M.pull b)) (ψ : K → (T ⟶ Y)) (ε : K → ℤ)
    {φ₁ : K → (Y₁ ⟶ X₁)} (s : LB.Gen (LB.LinComb L φ₁ ε)) (f₁ : T ⟶ Y₁)
    {φ₂ : K → (Y₂ ⟶ X₂)} (t : LB.Gen (LB.LinComb M φ₂ ε)) (f₂ : T ⟶ Y₂) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) (p : K → M.ι) (q : K → L.ι), (∀ k, b (ψ k (r z)) ∈ M.U (p k)) →
    (∀ k, a (ψ k (r z)) ∈ L.U (q k)) →
    gm (r ≫ f₂) z (LB.wchart M φ₂ p) (t.s p) =
      (∏ k, wv w (r ≫ ψ k) z (p k) (q k) ^ ε k) * gm (r ≫ f₁) z (LB.wchart L φ₁ q) (s.s q)
variable {w : LB.Iso (L.pull a) (M.pull b)} {ψ : K → (T ⟶ Y)} {ε : K → ℤ}
  {φ₁ : K → (Y₁ ⟶ X₁)} {s : LB.Gen (LB.LinComb L φ₁ ε)} {f₁ : T ⟶ Y₁}
  {φ₂ : K → (Y₂ ⟶ X₂)} {t : LB.Gen (LB.LinComb M φ₂ ε)} {f₂ : T ⟶ Y₂}
end General
section Rigid
variable {X X' T Y : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
end Rigid
section Cube
open GlobalTheory.IndefiniteRowSideFullHecke.SeparatedSymmetricModel
variable {S S' : Scheme.{0}} (p : S' ⟶ S) {G : Over S} {H T : Over S'}
end Cube
section Clauses
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SeparatedSymmetricModel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {e : ℕ}
structure GtMatch (g : GtCoord I D e G) (j : CanonicalRigidImages.GtIso D I e G) : Prop where
  q : g.q = j.q
  i : g.i = j.i
  t : ∀ χ, HEq (g.t χ) (j.x χ)
variable {LG : RigLB G} {g : GtCoord I D e G} {j : CanonicalRigidImages.GtIso D I e G}
  {w : LB.Iso (LG.L.pull (fstG I e G).left) (D.P.L.pull g.pG.left)}
  {ph : LB.Iso (LG.L.pull (toG I e G).F) (D.P.L.pull (toB j).F)}
end Clauses
section Main
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SeparatedSymmetricModel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {rA : LB.Gen (A.L.pull (eSec A.A))}
structure Match (u : Out.UnifPre I D A G) (v : SeparatedSymmetricModel.UnifPre R I D A rA G) : Prop where
  gen : v.gen = u.gen.symm
  LG : v.LG = u.LG
  cub : HEq v.cub u.cubG
  sym : HEq v.sym u.symG
  gt : ∀ e, GtMatch (u.gt e) (v.j e)
  w : ∀ e, HEq (u.w e) (v.ph e)
end Main
end GlobalTheory.UnifPreCompare


