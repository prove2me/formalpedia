-- Prove2me | solution 1 for GlobalTheory.PrimVan.ptCls_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:30:36.84883+00:00
-- url     : https://prove2.me/submissions/17eac71f-7912-4cb1-aeb2-b6f60d03b370

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_c6.hex_c7.Thm_GlobalTheory_AbSquare_exists_gen_of_mem_chart
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_ca.Thm_GlobalTheory_PrimNorm_hasGen_iff
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_PrimNorm_prod_square
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
variable {K : Type} [Field K] {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  {M : LB B.left}
namespace GlobalTheory.PrimVan
theorem _root_.solution (hM : M.IsLB) (hu : ∃ u : LB.Gen (abelian₂ B M), u.IsGen)
    {T : Over (Spec (CommRingCat.of K))} (x y : T ⟶ B) :
    ptCls M T (x * y) = ptCls M T x * ptCls M T y ∧ ptCls M T 1 = 1 := by
  have h1 : ptCls M T 1 = 1 := by
    obtain ⟨i, hi⟩ := exists_chart hM (η[B].left (IsLocalRing.closedPoint K))
    have := (hasGen_iff hM (K := PUnit) (fun _ => (1 : T ⟶ B).left) fun _ => 1).1
      (AbSquare.exists_gen_of_mem_chart hM _ _ (fun _ => i) fun _ z => by
        change η[B].left ((toUnit T).left z) ∈ _
        have : (toUnit T).left z = IsLocalRing.closedPoint K :=
          Subsingleton.elim (α := PrimeSpectrum K) _ _
        rw [this]; exact hi)
    rwa [Fintype.prod_unique, zpow_one] at this
  refine ⟨?_, h1⟩
  have h := (hasGen_iff hM _ _).1 (MulPull.HasGen.pull hu (lift x y).left)
  have h' := (prod_square (lift x y) (fst B B) (snd B B) (cls M)).symm.trans h
  rw [lift_fst, lift_snd] at h'
  change ptCls M T (x * y) * (ptCls M T x)⁻¹ * (ptCls M T y)⁻¹ * ptCls M T 1 = 1 at h'
  rw [h1, _root_.mul_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, _root_.mul_comm (ptCls M T y)] at h'
  exact h'
end GlobalTheory.PrimVan
