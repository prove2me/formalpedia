-- Prove2me | solution 1 for GlobalTheory.TorusTateLie.weilChar_cochar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:20.215508+00:00
-- url     : https://prove2.me/submissions/de039398-41d1-4317-b7d4-2ba31e85275c

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_TorusTateLie_evalChar_gm
import Theorems.hex_97.hex_b7.Thm_GlobalTheory_TorusTateLie_finite_flat_gm
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_TorusTateLie_gm_ext
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_63.hex_14.Thm_GlobalTheory_HTLat_pow_pairT
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_WeilIntegral_InOpen_comp
import Theorems.hex_58.hex_85.Thm_GlobalTheory_torsionCharacter_ext_and_exists_of_integral_points
import Theorems.hex_b1.hex_d5.Thm_P2M_GlobalTheory_ExtensionTorsion_torsionHom___7b2405716da4
import Theorems.hex_87.hex_67.Thm_P2M_GlobalTheory_KernelNoTorsion_torsion__pow_0f791edbd64c
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateTest GlobalTheory.PDiv GlobalTheory.SplitTorusPow
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusTateLie
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0}
  {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ) (φ : GmO O ⟶ P.Gt) [IsMonHom φ]
  (ζ : Tate p (specO O O ⟶ GmO O)) (hζ : Tate.map p (evalChar C (ULift.up (1 : ℤ))) ζ = P.eps.1)
include hζ
namespace GlobalTheory.TorusTateLie
theorem _root_.solution (t : P.T) (n : ℕ) :
    ExtensionTorsion.torsionHom φ (p ^ n) ≫ (P.weilChar t).χ n = torsion.ι (GmO O) (p ^ n) ^
      digit n (pairT P.A P.eps (Tate.map p (P.toA.comp (ptsHom φ)) ζ) t) := by
  have hN := one_le_ppow p n
  refine (torsionCharacter_ext_and_exists_of_integral_points C v O P.integers (GmO O) (p ^ n) hN
    (finite_flat_gm _ hN).1 (finite_flat_gm _ hN).2).1 _ _ fun w => gm_ext C P.integers.hom_inj ?_
  have hz : evalChar C (ULift.up (1 : ℤ)) (ζ.lev n) = P.eps.1.lev n := congrArg (·.lev n) hζ
  haveI : NeZero (p ^ n) := ⟨by omega⟩
  obtain ⟨k, -, hk⟩ := (P.eps.isPrimitiveRoot n).eq_pow_of_mem_rootsOfUnity
    (ξ := evalChar C (ULift.up (1 : ℤ)) (w ≫ torsion.ι (GmO O) (p ^ n))) ((mem_rootsOfUnity _ _).2 (by
      rw [← map_pow, ← MonObj.comp_pow, torsionι_pow, MonObj.comp_one, map_one]))
  have hw : w ≫ torsion.ι (GmO O) (p ^ n) = ζ.lev n ^ k :=
    gm_ext C P.integers.hom_inj (by rw [map_pow, hz, hk])
  rw [MonObj.comp_pow, map_pow, ← hk, ← pow_mul, mul_comm, pow_mul, pow_pairT,
    ← weil_pow_left hN (Tate.lev_pow _ n) (t.lev_pow n)]
  refine Units.ext ?_
  rw [evalChar_gm, ← Category.assoc, P.isWeilChar_weilChar, Category.assoc, ExtensionTorsion.torsionHom_ι,
    ← Category.assoc, hw, Tate.lev_map, ← map_pow]
  rfl
end GlobalTheory.TorusTateLie
