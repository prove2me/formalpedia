-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.theta_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:18.156153+00:00
-- url     : https://prove2.me/submissions/21d683e3-d6f4-4b16-a86b-aa53840e9cd4

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_81.hex_79.Thm_GlobalTheory_CompanionTheory_GrForm_FrameEx_inU_of_SS
import Theorems.hex_31.hex_76.Thm_GlobalTheory_CompanionTheory_GrForm_ev_str
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
open GlobalTheory.CompanionTheory.GrForm
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution {V : Z.Opens} {s d : ℕ} (E : Frame (sP (SS q 1 s V)) d) (σ : ∀ T, E.D ⟶ T)
    (θ : Γ(Z, V) ≃+* (sP (SS q 1 s V)).A.obj E.D) (hGr : E.GrConst (sFil (SS q 1 s V)))
    (hbot : (sFil (SS q 1 s V) 1).S E.D = ⊥)
    (hpt : ∀ (T : (SS q 1 s V).FullSubcategory) (h : InU V T.obj) (f : Γ(Z, V)),
        Ideal.Quotient.mk T.obj.J (show T.obj.B from ((sP (SS q 1 s V)).A.map (σ T)).hom (θ f)) = ev T.obj h f) :
    ∃ θ' : Sec q V ≃ₐ[K] (sP (SS q 1 s V)).A.obj E.D, ∀ f : Γ(Z, V), θ' f = θ f := by
  have hF : IsFil (sP (SS q 1 s V)) (sFil (SS q 1 s V)) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil _
  have hJ : E.D.obj.J = ⊥ := by
    have := hF.one E.D
    rw [hbot] at this
    exact this.symm
  have hD : InU V E.D.obj := FrameEx.inU_of_SS _ E.D.property
  have hid : ∀ x : (sP (SS q 1 s V)).A.obj E.D, ((sP (SS q 1 s V)).A.map (σ E.D)).hom x = x := by
    intro x
    have h1 := hGr 0 (σ E.D) (𝟙 _) (x := x) (by
      rw [hF.top _ (by simp)]
      trivial)
    have h2 : (sFil (SS q 1 s V) (((0 : ℕ) : ℤ) + 1)).S E.D = ⊥ := by simpa using hbot
    rw [h2, Ideal.mem_bot, sub_eq_zero, CategoryTheory.Functor.map_id] at h1
    exact h1
  refine ⟨AlgEquiv.ofRingEquiv (f := θ) fun k => ?_, fun _ => rfl⟩
  have h1 := hpt E.D hD (strV q V k)
  rw [ev_str, hid] at h1
  have h2 := Ideal.Quotient.eq.1 h1
  rw [hJ, Ideal.mem_bot, sub_eq_zero] at h2
  exact h2
end GlobalTheory.CompanionTheory.AffOmP
