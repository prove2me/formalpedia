-- Prove2me | solution 1 for GlobalTheory.FormalValue.tau_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:01.253821+00:00
-- url     : https://prove2.me/submissions/ffcb2fff-dd53-4827-8c33-7953508d8a5e

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FormalValue_toStkA_map_valR
import Theorems.hex_33.hex_2a.Thm_GlobalTheory_FormalValue_HasCoords_top_le_chart
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_FormalValue_HasCoords_toStkA_wVal
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_FormalValue_eq_of_forall_mk_eq
import Theorems.hex_c8.hex_42.Thm_GlobalTheory_FormalValue_isTau_tau
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_7f.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_isGen
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable {J : Ideal S} [IsLocalRing S] [IsAdicComplete J S] {jL jL' : U.LG.L.ι} {jM jM' : D.toPre.P.L.ι}
namespace GlobalTheory.FormalValue
theorem _root_.solution (h : IsFormalPt U J g x) (hL : ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL) (hL' : ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL')
    (hM : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM) (hM' : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM') :
    (tau U J x jL jM).val * valR (basePt g) _ (D.toPre.P.L.g jM jM').val =
      valR x _ (U.LG.L.g jL jL').val * (tau U J x jL' jM').val := by
  refine eq_of_forall_mk_eq J fun e => ?_
  have := isLocalRing_quotient_pow (ne_top_of_isHausdorff J) e
  obtain ⟨y, hy⟩ := h e
  set z := cpt (S ⧸ J ^ (e + 1))
  have m := hy.top_le_chart hL hM (show z ∈ (⊤ : (Sp (S ⧸ J ^ (e + 1))).Opens) from trivial)
  have m' := hy.top_le_chart hL' hM' (show z ∈ (⊤ : (Sp (S ⧸ J ^ (e + 1))).Opens) from trivial)
  have w : wv U e y z jM jL = _ * _ * wv U e y z jM' jL' :=
    gm_isGen (U.w_gen e) y z (fun _ => jM) (fun _ => jM') (fun _ => jL) (fun _ => jL') m.1 m'.1 m.2 m'.2
  rw [gm_pull_g _ _ y z _ _ m.1 m'.1, gm_pull_g _ _ y z _ _ m.2 m'.2, hy.1, hy.2.1] at w
  have t := congrArg (toStkA z) (isTau_tau h hL hM e y hy.1)
  have t' := congrArg (toStkA z) (isTau_tau h hL' hM' e y hy.1)
  rw [map_mul, map_one, hy.toStkA_wVal hL hM] at t
  rw [map_mul, map_one, hy.toStkA_wVal hL' hM'] at t'
  have gM : ⊤ ≤ basePt g ⁻¹ᵁ (D.toPre.P.L.U jM ⊓ D.toPre.P.L.U jM') := fun _ hz => ⟨hM hz, hM' hz⟩
  have gL : ⊤ ≤ x ⁻¹ᵁ (U.LG.L.U jL ⊓ U.LG.L.U jL') := fun _ hz => ⟨hL hz, hL' hz⟩
  apply toStkA_injective
  rw [map_mul, map_mul, map_mul, map_mul, toStkA_map_valR _ _ _ _ gM, toStkA_map_valR _ _ _ _ gL,
    gs_unit _ _ (D.toPre.P.L.U jM ⊓ D.toPre.P.L.U jM') (top_le_comp gM _ trivial),
    gs_unit _ _ (U.LG.L.U jL ⊓ U.LG.L.U jL') (top_le_comp gL _ trivial),
    Units.eq_inv_of_mul_eq_one_right t, Units.eq_inv_of_mul_eq_one_right t', ← Units.val_mul, ← Units.val_mul, w]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.FormalValue
