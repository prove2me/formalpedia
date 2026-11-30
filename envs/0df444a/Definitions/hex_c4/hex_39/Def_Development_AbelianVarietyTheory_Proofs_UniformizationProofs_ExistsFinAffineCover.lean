-- Prove2me | Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:44:23.983244+00:00
-- url     : https://prove2.me/theorems/c439df50-ca28-444e-8ac1-058b37291cb8
-- title:
--   Exists Fin Affine Cover
-- statement:
--   Definitions and structural lemmas for Exists Fin Affine Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFinAffineCover.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_AbLaw_cechLB_d
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.PrimNorm
noncomputable section
namespace GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
theorem gm_tw_one (A B : LB Y) (y : Y) (p q : A.ι × B.ι) (hp : y ∈ A.U p.1 ⊓ B.U p.2)
    (hq : y ∈ A.U q.1 ⊓ B.U q.2) :
    gm (𝟙 Y) y (A.U p.1 ⊓ B.U p.2 ⊓ (A.U q.1 ⊓ B.U q.2)) ((tw A B 1).g p q) =
      gm (𝟙 Y) y _ (A.g p.1 q.1) * gm (𝟙 Y) y _ (B.g p.2 q.2) := by
  refine (gm_div (pw B (-1)) A (𝟙 Y) y p q ⟨hp, hq⟩).trans ?_
  congr 1
  change (gm (𝟙 Y) y (B.U p.2 ⊓ B.U q.2) (B.g p.2 q.2 ^ (-1 : ℤ)))⁻¹ = _
  rw [zpow_neg_one, map_inv, inv_inv]
def chartTw (M : LB X) (p q : Y ⟶ X) :
    ChartPull (tw (M.pull p) (M.pull q) 1) (LB.LinComb M (K := Fin 2) ![p, q] ![1, 1]) (𝟙 Y) :=
  have le : ∀ a : (M.pull p).ι × (M.pull q).ι, (M.pull p).U a.1 ⊓ (M.pull q).U a.2 ≤
      LB.wchart M (K := Fin 2) ![p, q] ![a.1 PUnit.unit, a.2 PUnit.unit] := fun a y hy =>
    Set.mem_iInter.2 fun k => by
      fin_cases k
      exacts [mem_pull.1 hy.1, mem_pull.1 hy.2]
  { idx := fun a => ![a.1 PUnit.unit, a.2 PUnit.unit]
    le := le
    g := fun y a b ha hb => by
      refine (gm_tw_one (M.pull p) (M.pull q) y a b ha hb).trans (Eq.trans ?_
        (gm_linComb M _ _ (𝟙 Y) y _ _ (le a ha) (le b hb)).symm)
      rw [gm_pull_g M p (𝟙 Y) y _ _ ha.1 hb.1, gm_pull_g M q (𝟙 Y) y _ _ ha.2 hb.2, Fin.prod_univ_two]
      exact congrArg₂ (· * ·) (zpow_one _).symm (zpow_one _).symm }
def chartTwTriv (N : LB Y) (q : Y ⟶ Y') :
    ChartPull (tw N ((Inh.trivLB Y').pull q) 1) N (𝟙 Y) where
  idx a := a.1
  le _ _ hy := hy.1
  g y a b ha hb := by
    refine (gm_tw_one N ((Inh.trivLB Y').pull q) y a b ha hb).trans ?_
    rw [Inh.linComb_triv_g, map_one, _root_.mul_one]
def chartInv (M : LB X) :
    ChartPull (pw M (-1)) (LB.LinComb M (K := PUnit) (fun _ => 𝟙 X) fun _ => -1) (𝟙 X) :=
  have le : ∀ i : M.ι, M.U i ≤ LB.wchart M (K := PUnit) (fun _ => 𝟙 X) fun _ => i := fun _ _ hy =>
    Set.mem_iInter.2 fun _ => hy
  { idx := fun i _ => i
    le := le
    g := fun y i j hi hj => by
      refine Eq.trans ?_ (gm_linComb M _ _ (𝟙 X) y _ _ (le i hi) (le j hj)).symm
      rw [Fintype.prod_unique, Category.id_comp]
      exact map_zpow _ _ _ }
variable {K : Type} [Field K] {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  {M : LB B.left}
def homologyZeroEquiv {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) (N : LB X) {κ : Type}
    [LinearOrder κ] {D : κ → X.Opens} (hc : ⨆ i, D i = ⊤) :
    (cechLB f N D).homology 0 ≃ₗ[R] SecOnR f N ⊤ :=
  (cechHomologyZeroIso (secCube f N D)).toLinearEquiv.trans
    ((LinearEquiv.ofEq (LinearMap.ker (GlobalTheory.Cube.d (secCube f N D) (0 + 1)))
      (LinearMap.ker ((cechLB f N D).d 0 1).hom) (by rw [cechLB_d f N D 0]; rfl)).trans
      (CechOne.kerEquiv N f (fun _ => le_top) hc.ge).symm)
end GlobalTheory.PrimVan


