-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.frame_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:18:10.999372+00:00
-- url     : https://prove2.me/submissions/4910979a-3bd7-454b-9a96-85585fc10100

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
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_unique
import Theorems.hex_65.hex_b8.Thm_GlobalTheory_CompanionTheory_AffOmP_form_add
import Theorems.hex_b9.hex_35.Thm_GlobalTheory_CompanionTheory_AffOmP_form_smul
import Theorems.hex_13.hex_d3.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_smul
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_6b.hex_6a.Thm_GlobalTheory_CompanionTheory_AltForm_form_alternating
import Theorems.hex_6a.hex_38.Thm_GlobalTheory_CompanionTheory_CocProd_rep_form
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_smul
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (a : ℕ) :
    ∃ Cl : (Fin a → Fin d) → Φ.A.obj E.D →ₗ[R] CH.H (gr Fil (a : ℤ)) a,
      (∀ I x, Rep (Fil (a : ℤ)) (Fil ((a : ℤ) + 1)) (E.form σ I x) (Cl I x)) ∧
      (∀ I, ¬ Function.Injective I → Cl I = 0) ∧
      ∀ (I : Fin a → Fin d) (π : Equiv.Perm (Fin a)) x, Cl (I ∘ π) x = (Equiv.Perm.sign π : ℤ) • Cl I x := by
  have hx0 : ∀ x : Φ.A.obj E.D, x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := fun x => by
    rw [hF.top _ (by simp)]
    trivial
  have hex : ∀ (I : Fin a → Fin d) (x : Φ.A.obj E.D), ∃ c, Rep (Fil (a : ℤ)) (Fil ((a : ℤ) + 1)) (E.form σ I x) c :=
    fun I x => GlobalTheory.CompanionTheory.CocProd.rep_form hF E σ hc a 0 (a : ℤ) (by simp) I x (hx0 x)
  choose c hcr using hex
  let Cl : (Fin a → Fin d) → Φ.A.obj E.D →ₗ[R] CH.H (gr Fil (a : ℤ)) a := fun I =>
    { toFun := c I
      map_add' := fun x y => rep_unique (hcr I (x + y)) (GlobalTheory.CompanionTheory.GrForm.rep_add (fun s => by
        rw [form_add, sub_self]
        exact zero_mem _) (hcr I x) (hcr I y))
      map_smul' := fun r x => rep_unique (hcr I (r • x)) (by
        have e : E.form σ I (r • x) = fun s => r • E.form σ I x s := funext (form_smul E σ I r x)
        rw [e]
        exact rep_smul r (hcr I x)) }
  refine ⟨Cl, hcr, fun I hI => ?_, fun I π x => ?_⟩
  · ext x
    exact (GlobalTheory.CompanionTheory.AltForm.form_alternating hF E σ hc a 0 (a : ℤ) (by simp) I x (hx0 x) _ (hcr I x)).1 hI
  · exact rep_unique (hcr (I ∘ π) x)
      ((GlobalTheory.CompanionTheory.AltForm.form_alternating hF E σ hc a 0 (a : ℤ) (by simp) I x (hx0 x) _ (hcr I x)).2.1 π)
end GlobalTheory.CompanionTheory.AffOmP
