-- Prove2me | solution 1 for GlobalTheory.KerDia.Eqv.thCEq_of_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:04:12.736303+00:00
-- url     : https://prove2.me/submissions/40acb676-9c3b-406e-857a-9c388fa14734

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_05.hex_14.Thm_Formalism_L2_Ker_conjE_apply
import Theorems.hex_17.hex_ab.Thm_Formalism_L2_Ker_divLat_map
import Theorems.hex_7e.hex_5d.Thm_Formalism_L2_Ker_divLat_mul_of
import Theorems.hex_a0.hex_6b.Thm_Formalism_L2_Ker_homAt_gmap
import Theorems.hex_1f.hex_6a.Thm_Formalism_L2_Ker_indTieD_of_la
import Theorems.hex_79.hex_55.Thm_Formalism_L2_Ker_isSdLat_gmap
import Theorems.hex_dc.hex_d7.Thm_Formalism_L2_Ker_latSum_map
import Theorems.hex_ed.hex_95.Thm_Formalism_L2_Ker_mulLat_map
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_MomT_ThShape_volC_pos
import Theorems.hex_c1.hex_63.Thm_GlobalTheory_OrthoCoord_span_eq_top
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_ThetaMove_VolumePos_volC_pos
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_ThetaTranslSpan_span_eq_top
import Theorems.hex_60.hex_4a.Thm_GlobalTheory_finite_divLat_quot_mulLat_homAt
import Theorems.hex_1c.hex_59.Thm_GlobalTheory_latSum_thInd_eq_thC
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.KerDia.Eqv
theorem _root_.solution {X : Fields} (A : Amb X) (a b : ℕ) (Sa : Finset (HeightOneSpectrum (𝓞 X.E))) (hL : A.LaHyp a b Sa) (h0 : A.AA ≠ ⊥)
    (hT : ∀ D, 0 < D → A.ThIndEq a b Sa D) : A.ThCEq a b Sa := by
  intro γ γ' N N' cA cB Ξ hN hN' hA hB hΞ hS z
  have key : ∀ (M : Submodule (𝓞 X.E) (Sp X.E a)) (M' : Submodule (𝓞 X.E) (Sp X.E b)) (Φ : HomE X.E a b → ℂ), IsSdLat M → IsSdLat M' →
      (∀ x, Φ x ≠ 0 → x ∈ divLat cA (homAt Sa M M')) → (∀ x y, y ∈ mulLat cB (homAt Sa M M') → Φ (x + y) = Φ x) → ∀ w,
      thC (X.embC A.σ₀) A.δ A.d A.sc A.AA Sa M M' (cA * cB) Φ (A.e a b M M') w =
        latSum (divLat cA (homAt Sa M M')) (mulLat cB (homAt Sa M M')) fun x => Φ x * A.thInd Sa M M' cB x w :=
    fun M M' Φ hM hM' h1 h2 w => (GlobalTheory.latSum_thInd_eq_thC X A a b Sa M M' cA cB Φ (indTieD_of_la A a b Sa _ (Nat.mul_pos hA hB) hL)
      hM hM' hA hB (GlobalTheory.ThetaMove.VolumePos.volC_pos X.E a b A.AA Sa M M' hM.1.fg hM'.1.fg hM.1.span_eq_top hM'.1.span_eq_top
        hL.2.2.2.2.1 h0) (GlobalTheory.finite_divLat_quot_mulLat_homAt X.E a b Sa M M' cA cB hM.1 hM'.1 hA hB) h1 h2 w).symm
  have hmul : mulLat cB (homAt Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N')) =
      (mulLat cB (homAt Sa N N')).map (conjE γ.1 γ'.1 : HomE X.E a b →ₗ[𝓞 X.E] HomE X.E a b) := by rw [homAt_gmap, mulLat_map]
  have hdiv : divLat cA (homAt Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N')) =
      (divLat cA (homAt Sa N N')).map (conjE γ.1 γ'.1 : HomE X.E a b →ₗ[𝓞 X.E] HomE X.E a b) := by rw [homAt_gmap, divLat_map]
  have hinv : ∀ x w, w ∈ mulLat cB (homAt Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N')) →
      Ξ ((conjE γ.1 γ'.1).symm (x + w)) = Ξ ((conjE γ.1 γ'.1).symm x) := fun x w hw => by
    rw [hmul] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rw [map_add]
    exact (congrArg (fun t => Ξ (_ + t)) (LinearEquiv.symm_apply_apply _ y)).trans (hΞ _ y hy)
  have hadd : ∀ x w, w ∈ mulLat cB (homAt Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N')) →
      A.thInd Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N') cB (x + w) = A.thInd Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N') cB x :=
    fun x w hw => by
      have h : A.IsLift Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N') cB (x + w) =
          A.IsLift Sa (Formalism.HermitianLatticesTheory.gmap γ.1 N) (Formalism.HermitianLatticesTheory.gmap γ'.1 N') cB x := by
        funext s
        refine propext (and_congr_right fun _ => ?_)
        rw [← sub_sub]
        exact Submodule.sub_mem_iff_left _ hw
      unfold Amb.thInd Amb.liftW
      rw [h]
  rw [key N N' _ hN hN' (fun x hx => by_contra fun h => hx (by rw [hS x h, map_zero])) fun x y hy => congrArg A.σ₀ (hΞ x y hy)]
  refine (key _ _ (fun x => A.σ₀ (Ξ ((conjE γ.1 γ'.1).symm x))) (isSdLat_gmap hN γ) (isSdLat_gmap hN' γ') (fun x hx => ?_)
    (fun x y hy => congrArg A.σ₀ (hinv x y hy)) z).trans ?_
  · rw [hdiv, Submodule.mem_map_equiv]
    exact by_contra fun h => hx (by rw [hS _ h, map_zero])
  rw [hdiv, hmul, latSum_map]
  · unfold latSum
    refine finsum_congr fun q => ?_
    beta_reduce
    rw [LinearEquiv.symm_apply_apply, conjE_apply,
      hT (cA * cB) (Nat.mul_pos hA hB) γ γ' N N' cB _ ⟨hN, hN', hB, Dvd.intro_left _ rfl, divLat_mul_of cA cB _ (Subtype.prop _)⟩ z]
  · intro x w hw
    rw [← hmul] at hw
    rw [hinv x w hw, hadd x w hw]
end GlobalTheory.KerDia.Eqv
