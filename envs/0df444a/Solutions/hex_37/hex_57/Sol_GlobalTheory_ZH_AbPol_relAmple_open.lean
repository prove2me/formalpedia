-- Prove2me | solution 1 for GlobalTheory.ZH.AbPol.relAmple_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:02:16.480607+00:00
-- url     : https://prove2.me/submissions/3036df15-a846-4aa1-8888-420f0e7a9e2e

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_ab.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZeroStatement
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_08.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelRelAmpleAndPrincipalAbelianLocus
import Theorems.hex_6c.hex_cf.Thm_GlobalTheory_ZH_AbPol_relAmple_affine
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_AmpleLocal_relAmple_of_locally
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.AbPol
open GlobalTheory.CechPic
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
namespace GlobalTheory.ZH.AbPol
theorem _root_.solution [IsLocallyNoetherian M.Z] (hO : S.Over₀ M U₀) {EE : M.Lat S.J} (hs : Q.SecO EE) (hA : Q.Ab)
    (W : M.Z.Opens) (hW : (W : Set M.Z) ⊆ abLocus Q.G) :
    RelAmple ((Over.pullback W.ι).obj Q.G) (Q.L.L.pull (pullback.fst Q.G.hom W.ι)) := by
  have hL := Q.L.isLB
  have : IsProper ((Over.pullback W.ι).obj Q.G).hom := hA.2 W hW
  refine AmpleLocal.relAmple_of_locally _ _ _ (pull_isLB hL _) inferInstance inferInstance fun s => ?_
  obtain ⟨B, b, hz, -, hb⟩ := EE.loc s.1
  obtain ⟨V, hV, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (U := B ⊓ W) (x := s.1) ⟨hz, s.2⟩
  have ha := relAmple_affine Q hO hs hA V hV ⟨_, hx⟩ (fun z hz => hW (hle hz).2) b fun z hz => hb z (hle hz).1
  refine ⟨W.ι ⁻¹ᵁ V, hx, ?_⟩
  have h := IsPullback.of_hasPullback Q.G.hom W.ι
  have le' : pullback.snd Q.G.hom W.ι ⁻¹ᵁ (W.ι ⁻¹ᵁ V) ≤ pullback.fst Q.G.hom W.ι ⁻¹ᵁ (Q.G.hom ⁻¹ᵁ V) :=
    fun y hy => (congrArg (fun q => q y ∈ V) h.w).mpr hy
  let ψ := (pullback.fst Q.G.hom W.ι).resLE _ _ le'
  have hψ : ψ ≫ (Q.G.hom ⁻¹ᵁ V).ι = _ ≫ pullback.fst Q.G.hom W.ι := Scheme.Hom.resLE_comp_ι _ le'
  have H : IsPullback ψ (pullback.snd Q.G.hom W.ι ∣_ (W.ι ⁻¹ᵁ V)) (Q.G.hom ∣_ V) (W.ι ∣_ V) := by
    refine IsPullback.of_right ?_ ?_ (isPullback_morphismRestrict Q.G.hom V).flip
    · rw [hψ, morphismRestrict_ι]
      exact (isPullback_morphismRestrict _ _).flip.paste_horiz h
    · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        reassoc_of% hψ, h.w, morphismRestrict_ι_assoc]
  obtain ⟨w, hw⟩ : LBIso ((Q.L.L.pull (pullback.fst Q.G.hom W.ι)).pull
      (pullback.snd Q.G.hom W.ι ⁻¹ᵁ (W.ι ⁻¹ᵁ V)).ι) ((Q.L.L.pull (Q.G.hom ⁻¹ᵁ V).ι).pull ψ) := by
    refine (cls_eq_iff (pull_isLB (pull_isLB hL _) _) (pull_isLB (pull_isLB hL _) _)).1 ?_
    rw [cls_pull (pull_isLB hL _), cls_pull (pull_isLB hL _), cls_pull hL, cls_pull hL, ← pull_comp, ← pull_comp, hψ]
  have : IsAffine V := hV
  exact relAmple_pull (A := Over.mk (Q.G.hom ∣_ V)) (A' := Over.mk (pullback.snd Q.G.hom W.ι ∣_ (W.ι ⁻¹ᵁ V))) H
    (pull_isLB hL _) (pull_isLB (pull_isLB hL _) _) ((isGen_iff w).1 hw) ⊤ (isAffineOpen_top _) (fun _ => trivial) ha
end GlobalTheory.ZH.AbPol
