-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.swapCast_symm_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:52:01.752724+00:00
-- url     : https://prove2.me/submissions/ca22ab1e-79e4-4ead-9c3b-5f9d313fc363

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_StdFrameCong_swapCast_rfl_symm_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution {F1 : Subfield E} (h : F1 = maximalRealSubfield E) {n : ℕ}
    (L : Set (Fin n → E)) (hL : ∀ (y : 𝓞 E) (x : Fin n → E), x ∈ L → (fun i => (y : E) * x i) ∈ L)
    {c : AL E} (hc : c ∈ ALint E) {w : Fin n → GlobalTheoryTheory.GenusMassVolumes.Af F1 ⊗[F1] E} (hw : w ∈ latHat F1 E L) :
    (swapCast h).symm c • w ∈ latHat F1 E L := by
  subst h
  induction hc using Subring.closure_induction generalizing w with
  | mem x hx =>
    induction hw using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, hb, x', hx', rfl⟩ := hz
      rcases hx with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩
      · apply AddSubgroup.subset_closure
        refine ⟨b, hb, fun i => (y : E) * x' i, hL y x' hx', ?_⟩
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, swapCast_rfl_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      · apply AddSubgroup.subset_closure
        refine ⟨a * b, fun v => ?_, x', hx', ?_⟩
        · rw [map_mul]
          exact mul_mem (ha v) (hb v)
        · funext i
          simp only [Pi.smul_apply, smul_eq_mul, swapCast_rfl_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | zero => simpa using (latHat F1 E L).zero_mem
    | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
    | neg u _ hu => rw [smul_neg]; exact neg_mem hu
  | zero => simpa using (latHat F1 E L).zero_mem
  | one => simpa using hw
  | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem (ha hw) (hb hw)
  | neg a _ ha => rw [map_neg, neg_smul]; exact neg_mem (ha hw)
  | mul a b _ _ ha hb => rw [map_mul, mul_smul]; exact ha (hb hw)
