-- Prove2me | Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:41:27.401844+00:00
-- url     : https://prove2.me/theorems/09c3f476-be8c-57fe-91cf-f5d365bad67d
-- title:
--   Finrank Of Is Sec Basis
-- statement:
--   Definitions and structural lemmas for Finrank Of Is Sec Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/FinrankOfIsSecBasis.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
def cstHom (p : Y ⟶ Spec (CommRingCat.of R)) (y : Y) : R →+* Y.presheaf.stalk y :=
  (Y.presheaf.germ (p ⁻¹ᵁ ⊤) y trivial).hom.comp
    ((p.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
def CmbAt (p : Y ⟶ Spec (CommRingCat.of R)) {N : LB Y} {n : ℕ} (b : Fin n → LB.Sec N) (r : Fin n → R)
    (s : LB.Sec N) (j : N.ι) (y : Y) : Prop :=
  gs (𝟙 Y) y (N.U j) (s.f j) = ∑ i, Tor.cst p y (r i) * gs (𝟙 Y) y (N.U j) ((b i).f j)
def Cmb (p : Y ⟶ Spec (CommRingCat.of R)) {N : LB Y} {n : ℕ} (b : Fin n → LB.Sec N) (r : Fin n → R)
    (s : LB.Sec N) : Prop := ∀ j, ∀ y ∈ N.U j, CmbAt p b r s j y
def Bas (p : Y ⟶ Spec (CommRingCat.of R)) (N : LB Y) {n : ℕ} (b : Fin n → LB.Sec N) : Prop :=
  ∀ s : LB.Sec N, ∃! r : Fin n → R, Cmb p b r s
def pullSec {A' : LB X'} {A : LB X} {h : X' ⟶ X} (c : ChartPull A' A h) (s : LB.Sec A) : LB.Sec A' where
  f i := (X'.presheaf.map (homOfLE (c.le i)).op).hom ((h.app _).hom (s.f (c.idx i)))
  compat i j := fn_ext fun y hy => by
    have v : ∀ i, y ∈ A'.U i → gs (𝟙 X') y (A'.U i) ((X'.presheaf.map (homOfLE (c.le i)).op).hom
        ((h.app _).hom (s.f (c.idx i)))) = gs h y (A.U (c.idx i)) (s.f (c.idx i)) := fun i hi =>
      (gs_res _ y _ hi _).trans ((gs_pull (𝟙 X') h y _ (c.le i hi) _).trans (by rw [Category.id_comp]))
    rw [gs_res _ y inf_le_left hy, gs_mul _ y _ hy, gs_res _ y inf_le_right hy, gs_unit _ y _ hy, v i hy.1, v j hy.2, c.g y i j hy.1 hy.2]
    exact gs_compat s h y (c.le i hy.1) (c.le j hy.2)
def chartPullPw (L : LB X) (F : Y ⟶ X) (a : ℤ) :
    ChartPull (LB.LinComb L (K := Fin 1) (fun _ => F) (fun _ => a)) (pw L a) F where
  idx j := j 0
  le j y hy := Set.mem_iInter.1 hy 0
  g y j j' hj hj' := by
    refine (gm_linComb L _ _ (𝟙 Y) y j j' hj hj').trans ?_
    rw [Fin.prod_univ_one, Category.id_comp]
    exact (map_zpow _ _ _).symm
section Transl
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {T : Over S}
end Transl
end GlobalTheory.SecTwist


