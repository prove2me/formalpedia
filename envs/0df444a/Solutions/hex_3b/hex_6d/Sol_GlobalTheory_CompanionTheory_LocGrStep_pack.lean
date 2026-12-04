-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:35.769347+00:00
-- url     : https://prove2.me/submissions/63768eea-4575-48e6-8d5d-34deaf5c447b

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_63.hex_68.Thm_GlobalTheory_CompanionTheory_LocGrStep_crit_shift
import Theorems.hex_1c.hex_d8.Thm_GlobalTheory_CompanionTheory_LocGrStep_rho_bij
import Theorems.hex_0c.hex_78.Thm_GlobalTheory_CompanionTheory_LocGrStep_pull_form
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_CompanionTheory_LocGrStep_delta_form
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_26.hex_56.Thm_GlobalTheory_CompanionTheory_PolySes_ses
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
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') : ∃ π ε θ, Pack Fil E σ r π ε θ := by
  have c1 := hQ r (by omega)
  have c0 := hQ (r - 1) (by omega)
  have c2 := hQ (r + 1) le_rfl
  have c1' : Q.Crit Fil (r - 1 + 1) := by simpa using c1
  obtain ⟨β, hi, he, hs, hf⟩ := GlobalTheory.CompanionTheory.PolySes.ses Q E Fil (fun r => Fil (r + 1)) r
    (fun r' T => hF.anti (by omega) T) c1 c0 (crit_shift Q c2) (crit_shift Q c1')
  let βσ : Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r ⟶ Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil (r - 1) :=
    Functor.whiskerLeft (Pt.Sσ σ) β
  obtain ⟨s1, s2, s3⟩ := CrystallineSemistableComparison.P.ses_cochains (alpha Q Fil σ r) βσ (fun T => hi _) (fun T => he _) (fun T => hs _)
  obtain ⟨δ, hδ, h0, e1, e2, e3⟩ := CrystallineSemistableComparison.P.les _ _ s1 s2 s3
  let e := fun (r : ℤ) (n : ℕ) => LinearEquiv.ofBijective (rho Q Fil σ r n) (rho_bij Q Fil σ r n)
  let fH := fun n => (CH.Mor.ofNatTrans (alpha Q Fil σ r)).hom.mapH n
  let gH := fun n => (CH.Mor.ofNatTrans βσ).hom.mapH n
  refine ⟨fun n => (e r n).symm.toLinearMap ∘ₗ fH n, fun n => δ n ∘ₗ (e (r - 1) n).toLinearMap,
    fun n => (e (r - 1) n).symm.toLinearMap ∘ₗ gH n ∘ₗ (e r n).toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b h => h0 ((e r 0).symm.injective h)
  · intro n b
    constructor
    · intro h
      have h' : fH (n + 1) b = 0 := (e r (n + 1)).symm.map_eq_zero_iff.1 h
      obtain ⟨m, rfl⟩ := (e3 n b).1 h'
      refine ⟨(e (r - 1) n).symm m, ?_⟩
      change δ n (e (r - 1) n ((e (r - 1) n).symm m)) = _
      rw [LinearEquiv.apply_symm_apply]
    · rintro ⟨a, rfl⟩
      change (e r (n + 1)).symm (fH (n + 1) (δ n (e (r - 1) n a))) = 0
      rw [(e3 n _).2 ⟨_, rfl⟩, map_zero]
  · intro n a
    constructor
    · intro h
      obtain ⟨m, hm⟩ := (e2 n _).1 h
      refine ⟨(e r n).symm m, ?_⟩
      change (e (r - 1) n).symm (gH n (e r n ((e r n).symm m))) = a
      rw [LinearEquiv.apply_symm_apply]
      exact (LinearEquiv.symm_apply_eq _).2 hm
    · rintro ⟨b, rfl⟩
      change δ n (e (r - 1) n ((e (r - 1) n).symm (gH n (e r n b)))) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact (e2 n _).2 ⟨_, rfl⟩
  · intro n b
    change (e (r - 1) n).symm (gH n (e r n ((e r n).symm (fH n b)))) = 0
    rw [LinearEquiv.apply_symm_apply, (e1 n _).2 ⟨b, rfl⟩, map_zero]
  · intro j q hr I x hx a b ha hb
    change (e r j).symm (fH j b) = a
    exact (LinearEquiv.symm_apply_eq _).2 (pull_form Q hF E σ hc j q r hr I x hx a b ha hb)
  · intro k q hr I x hx a w ha hw
    exact delta_form Q hF E σ hc k q hr I x hx β hf δ hδ a w ha hw
end GlobalTheory.CompanionTheory.LocGrStep
