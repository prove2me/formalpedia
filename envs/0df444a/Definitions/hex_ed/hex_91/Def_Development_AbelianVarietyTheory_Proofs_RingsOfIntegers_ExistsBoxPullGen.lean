-- Prove2me | Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T05:36:13.975042+00:00
-- url     : https://prove2.me/theorems/ed917b59-79a7-5c8d-9a0c-0f28c455f413
-- title:
--   Exists Box Pull Gen
-- statement:
--   Definitions and structural lemmas for Exists Box Pull Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxPullGen.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.BoxFamily
section General
variable {X X' Y Y' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
def om (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) (y : Z) (J : (Z ⟶ X) → M.ι) (J' : (Z ⟶ X') → M'.ι)
    (ψ : Z ⟶ X') : (Z.presheaf.stalk y)ˣ := bw w ψ y (fun i => J (ψ ≫ pr i)) (J' ψ)
def IsBoxPull (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K] {φ' : K → (Y' ⟶ X')}
    {φ : Fin j → K → (Y ⟶ X)} {ε : K → ℤ} (p : Fin j → (Y' ⟶ Y)) (hφ : ∀ i a, φ' a ≫ pr i = p i ≫ φ i a)
    (s' : LB.Sec (LB.LinComb M' φ' ε)) (s : ∀ i, LB.Sec (LB.LinComb M (φ i) ε)) : Prop :=
  ∀ (jN : K → Fin j → M.ι) (jM : K → M'.ι),
    (@id (Γ(Y', LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' jN ⊓ LB.wchart M' φ' jM)ˣ)
      ((LB.linCombIso w φ' ε).s (jN, jM))).val * rs inf_le_right (s'.f jM) =
      ∏ i, rs (inf_le_left.trans (box_le_of_comp M pr φ' (φ i) (p i) i (hφ i) jN))
        (((p i).app _).hom ((s i).f (fun a => jN a i)))
end General
section Deg
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
theorem cPoint_pr (T : Over (Spec (CommRingCat.of R))) (x : D'.X) (i : Fin j) :
    cP D' T x ≫ pD.pw.pr i = cP D T (pD.xe x i) := by
  rw [cP, Category.assoc, pD.c_pr]; rfl
theorem prB_pr (i : Fin j) : DegPre.prB D' F ≫ pD.pw.pr i = (TF (R := R) F ◁ pD.pw.pr i) ≫ DegPre.prB D F :=
  (whiskerLeft_snd _ _).symm
theorem shift_pr (x : D'.X) (i : Fin j) : (DegPre.prB D' F * cP D' _ x) ≫ pD.pw.pr i =
    (TF (R := R) F ◁ pD.pw.pr i) ≫ (DegPre.prB D F * cP D _ (pD.xe x i)) := by
  haveI := pD.pw.hom i
  rw [MonObj.mul_comp, MonObj.comp_mul, prB_pr, cPoint_pr, comp_cP]
theorem famφ_pr (α' : D'.X) (i : Fin j) (a : Fin 4) :
    DegPre.famφ D' F α' a ≫ (pD.pw.pr i).left = prB pD F i ≫ DegPre.famφ D F (pD.xe α' i) a := by
  haveI := pD.pw.hom i
  fin_cases a
  · exact congrArg (fun q => q.left) (prB_pr pD F i)
  · exact congrArg (fun q => q.left) (shift_pr pD F α' i)
  · exact congrArg (fun q => q.left) ((cPoint_pr pD (DegPre.BF D' F) α' i).trans
      (comp_cP D (TF (R := R) F ◁ pD.pw.pr i) _).symm)
  · exact congrArg (fun q : DegPre.BF D' F ⟶ D.P.A => q.left) ((MonObj.one_comp (pD.pw.pr i)).trans
      (MonObj.comp_one (M := D.P.A) (TF (R := R) F ◁ pD.pw.pr i)).symm)
section Values
variable {Z : Scheme.{0}} {y : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'
end Values
end Deg
section Main
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
end Main
end GlobalTheory.BoxFamily


