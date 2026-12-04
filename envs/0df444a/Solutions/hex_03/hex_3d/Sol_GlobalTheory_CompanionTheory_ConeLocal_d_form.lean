-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.d_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:08.805448+00:00
-- url     : https://prove2.me/submissions/3b2b59cc-659c-4d91-ac09-1b6bfc5959f1

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_1c.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorDifferentialRepresentative
import Theorems.hex_39.hex_5c.Thm_GlobalTheory_CompanionTheory_ConeLocal_alt_sum_form
import Theorems.hex_3e.hex_ca.Thm_GlobalTheory_CompanionTheory_ConeLocal_form_snoc
import Theorems.hex_cd.hex_c0.Thm_GlobalTheory_CompanionTheory_ConeLocal_ga_last
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_CompanionTheory_CocProd_ga_mem
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CocProd_prod_mem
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
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeLocal
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil)
    {p : Fin d → Φ.A.obj E.D → Φ.A.obj E.D} (hT : Taylor Fil E p) {j : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D)
    (s : ComposableArrows C (j + 1)) :
    ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • (Φ.A.map (toLast i s)).hom (E.form σ I x (face i s)) -
      (-1) ^ j * ∑ k : Fin d, E.form σ (Fin.snoc (α := fun _ => Fin d) I k) (p k x) s ∈ (Fil ((j : ℤ) + 1 + 1)).S _ := by
  set q := (Fin.last (j + 1)).succAbove (Fin.last j) with hq
  set T := s.obj (Fin.last (j + 1)) with hTdef
  set v : E.D ⟶ T := σ (s.obj q) ≫ s.map (homOfLE (Fin.le_last q)) with hv
  have hvl : (σ _ ≫ toLast (Fin.last (j + 1)) s) = v := rfl
  set g : Fin d → Φ.A.obj T := fun k => ga E σ k s q (Fin.last (j + 1)) (Fin.le_last _) with hg
  have hgτ : ∀ k, g k = E.τ k v (σ T) := fun k => ga_last E σ k s q (Fin.le_last _)
  have hg1 : ∀ k, g k ∈ (Fil ((1 : ℕ) : ℤ)).S T := fun k => ga_mem E σ hF k s q _ _
  have hdiff : ∀ k, g k * ((Φ.A.map v).hom (p k x) - (Φ.A.map (σ T)).hom (p k x)) ∈ (Fil ((2 : ℕ) : ℤ)).S T := by
    intro k
    have h0 : p k x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := by
      rw [hF.top _ (by norm_num)]; trivial
    have h1 := hc 0 v (σ T) h0
    have e1 : (((0 : ℕ) : ℤ) + 1) = ((1 : ℕ) : ℤ) := by norm_num
    rw [e1] at h1
    exact hF.mul 1 1 T (hg1 k) h1
  have hin : (Φ.A.map (σ T)).hom x - (Φ.A.map v).hom x - ∑ k, g k * (Φ.A.map (σ T)).hom (p k x) ∈ (Fil ((2 : ℕ) : ℤ)).S T := by
    have tay := hT T (σ T) v x
    have e2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := by norm_num
    rw [e2] at tay
    have e3 : (Φ.A.map (σ T)).hom x - (Φ.A.map v).hom x - ∑ k, g k * (Φ.A.map (σ T)).hom (p k x) =
        ((Φ.A.map (σ T)).hom x - (Φ.A.map v).hom x - ∑ k, E.τ k v (σ T) * (Φ.A.map v).hom (p k x)) +
          ∑ k, g k * ((Φ.A.map v).hom (p k x) - (Φ.A.map (σ T)).hom (p k x)) := by
      simp only [hgτ, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e3]
    exact Ideal.add_mem _ tay (Ideal.sum_mem _ fun k _ => hdiff k)
  have hfin := prod_mem hF (fun k : Fin j => ga E σ (I k) s k.castSucc.castSucc k.succ.castSucc (by rw [Fin.le_def]; simp))
    (fun k => ga_mem E σ hF _ s _ _ _) hin
  have e4 : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 1 + 1 := by push_cast; ring
  rw [e4] at hfin
  have e5 : ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • (Φ.A.map (toLast i s)).hom (E.form σ I x (face i s)) -
      (-1) ^ j * ∑ k : Fin d, E.form σ (Fin.snoc (α := fun _ => Fin d) I k) (p k x) s =
      (-1) ^ j * (headP E σ I s * ((Φ.A.map (σ T)).hom x - (Φ.A.map v).hom x - ∑ k, g k * (Φ.A.map (σ T)).hom (p k x))) := by
    rw [alt_sum_form, hvl]
    simp only [form_snoc, ← Finset.mul_sum]
    ring
  rw [e5]
  exact Ideal.mul_mem_left _ _ hfin
end GlobalTheory.CompanionTheory.ConeLocal
