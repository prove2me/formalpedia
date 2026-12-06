-- Prove2me | solution 1 for GlobalTheory.LieSemineg.mono_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:49.90884+00:00
-- url     : https://prove2.me/submissions/c07df8c9-0cec-4c2a-89a3-a971987d75d7

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_VB_IsTorsionFree_mono_of_injective_generic
import Theorems.hex_e8.hex_ed.Thm_GlobalTheory_VB_IsVB_free_stalk
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_5e.hex_5b.Thm_GlobalTheory_VB_IsVB_nonempty_basis_stalk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (toMod)
open GlobalTheory.Twist (resM resM_resM resM_self)
open GlobalTheory GlobalTheory.LieSemineg
namespace GlobalTheory.LieSemineg
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {L F : X.Modules} {g : ℕ} (hL : IsVB L 1) (hF : IsVB F g)
    (φ : L ⟶ F) (hφ : φ ≠ 0) : Mono φ := by
  refine IsTorsionFree.mono_of_injective_generic hL.isTorsionFree φ ?_
  obtain ⟨b⟩ := hL.nonempty_basis_stalk (genericPoint X)
  obtain ⟨c⟩ := hF.nonempty_basis_stalk (genericPoint X)
  have h0 : stalkLinear φ (genericPoint X) (b 0) ≠ 0 := fun h0 => hφ <| by
    have h1 : stalkLinear φ (genericPoint X) = 0 := b.ext fun j => by rwa [Subsingleton.elim j 0]
    ext V s
    by_cases hV : genericPoint X ∈ V
    · refine hF.isTorsionFree V hV _ ?_
      rw [← stalkLinear_germ, h1]
      rfl
    · exact Twist.sec_ext_of_cover (ι := Empty) (fun _ => V) (fun _ => le_rfl)
        (fun x hx => (hV (genericPoint_mem hx)).elim) fun x => x.elim
  rw [injective_iff_map_eq_zero]
  intro t ht
  rw [← b.sum_repr t, Fin.sum_univ_one] at ht ⊢
  rw [map_smul] at ht
  have := hF.free_stalk (genericPoint X)
  rw [(smul_eq_zero.1 ht).resolve_right h0, zero_smul]
end GlobalTheory.LieSemineg
