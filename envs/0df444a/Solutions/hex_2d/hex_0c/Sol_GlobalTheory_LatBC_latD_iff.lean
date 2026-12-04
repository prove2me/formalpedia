-- Prove2me | solution 1 for GlobalTheory.LatBC.latD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:24.984417+00:00
-- url     : https://prove2.me/submissions/6f40d361-3e29-4d82-9f64-805cf2f6162d

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Theorems.hex_5d.hex_a4.Thm_GlobalTheory_LatBC_bc_tprod
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC
namespace GlobalTheory.LatBC
theorem _root_.solution {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι] {N : ℕ} (F : GlobalTheory.ExpFrame.Frame l ι N)
    (lam : ι → ℕ → ℕ) (hlam : ∀ τ, Antitone (res N (lam τ))) (y : NablaT (PadicAlgCl l) N lam) :
    y ∈ F.latD lam ↔ ∃ x ∈ tensSub (deltaIn F.O N lam), bc F.emb N lam x = y := by
  constructor
  · intro hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, x, hx, rfl⟩ := hy
      choose x0 hx0 hmap using hx
      have hd : ∀ τ, x0 τ ∈ dualWeyl F.O N N (res N (lam τ)) :=
        fun τ => weylLeDual F.O N N le_rfl _ (hlam τ) (hx0 τ)
      let w : ∀ τ, deltaIn F.O N lam τ := fun τ => ⟨⟨x0 τ, hd τ⟩, hx0 τ⟩
      refine ⟨c • PiTensorProduct.tprod F.O (fun τ => (w τ : dualWeyl F.O N N (res N (lam τ)))), ⟨c • PiTensorProduct.tprod F.O w, ?_⟩, ?_⟩
      · rw [LinearMap.map_smul, PiTensorProduct.map_tprod]
        rfl
      · rw [LinearMap.map_smulₛₗ, bc_tprod]
        congr 2
        funext τ
        exact Subtype.ext (hmap τ)
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hb
      exact ⟨x + z, add_mem hx hz, map_add _ _ _⟩
    | neg a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨-x, neg_mem hx, map_neg _ _⟩
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [LinearMap.map_smul, PiTensorProduct.map_tprod, LinearMap.map_smulₛₗ, bc_tprod]
      exact AddSubgroup.subset_closure ⟨r, fun τ => dwMap F.emb N _ (m τ),
        fun τ => ⟨((m τ : dualWeyl F.O N N (res N (lam τ))) : MvPolynomial (Fin N × Fin N) F.O), (m τ).2, rfl⟩, rfl⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
end GlobalTheory.LatBC
