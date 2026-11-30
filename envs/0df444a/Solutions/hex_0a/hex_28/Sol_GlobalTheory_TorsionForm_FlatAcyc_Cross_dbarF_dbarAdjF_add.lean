-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:24.879117+00:00
-- url     : https://prove2.me/submissions/77070ef2-8452-42b4-848a-f76e45a4ff7d

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
import Theorems.hex_43.hex_7c.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_wedge_finsum
import Theorems.hex_15.hex_49.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_contr_finsum
import Theorems.hex_04.hex_25.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_d01_const_smul
import Theorems.hex_d8.hex_e3.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_anticomm
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_41.hex_36.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_neg
import Theorems.hex_fb.hex_18.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_smul
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_sum
import Theorems.hex_30.hex_e7.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_add_vector
import Theorems.hex_f3.hex_cc.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_contraction_comm
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_wedge_comm
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_2d.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_neg
import Theorems.hex_52.hex_53.Thm_P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross
namespace GlobalTheory.TorsionForm.FlatAcyc.Cross
theorem _root_.solution {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf01 : ∀ v, Differentiable ℝ (fun z => d01 f z v)) (hf10 : ∀ v, Differentiable ℝ (fun z => d10 f z v))
    (hψ10 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hmix : ∀ z v w, d01 (fun z' => d10 f z' v) z w = d10 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ) :
    dbarF (dbarAdjF G ψ f) z + dbarAdjF G ψ (dbarF f) z =
      -(∑ a, ∑ c, G a c • (d10 (fun z' => d01 f z' (ev c)) z (ev a) + d10 ψ z (ev a) • d01 f z (ev c))) -
      ∑ a, ∑ c, ∑ d, (G a c * d01 (fun z' => d10 ψ z' (ev a)) z (ev d)) •
        wedge (dzb 0 d) (contr (dzb 0 c) (f z)) := by
  set X : Fin g → Fin g → Ext (0 + 0 + g) := fun a d =>
    d10 (fun z' => d01 f z' (ev d)) z (ev a) + d10 ψ z (ev a) • d01 f z (ev d) with hX
  have h1 : dbarAdjF G ψ (dbarF f) z =
      -∑ a, ∑ c, ∑ d, G a c • contr (dzb 0 c) (wedge (dzb 0 d) (X a d)) := by
    have e : ∀ a, d10 (dbarF f) z (ev a) + d10 ψ z (ev a) • dbarF f z =
        ∑ d, wedge (dzb 0 d) (X a d) := by
      intro a
      have : d10 (dbarF f) z (ev a) =
          ∑ d, wedge (dzb 0 d) (d10 (fun z' => d01 f z' (ev d)) z (ev a)) := by
        have := d10_finset_sum' Finset.univ (F := fun d z' => wedge (dzb 0 d) (d01 f z' (ev d))) (P := z)
          (fun d _ => (wedgeR (dzb 0 d)).differentiableAt.comp z (hf01 _ z)) (ev a)
        refine this.trans (Finset.sum_congr rfl fun d _ => ?_)
        exact dz_wedge_comm _ (hf01 _ z) _
      rw [this, dbarF, Finset.smul_sum, ← Finset.sum_add_distrib]
      simp only [hX, wedge_add, wedge_smul]
    simp only [dbarAdjF, e, contr_finsum, Finset.smul_sum]
  have hd : ∀ a, DifferentiableAt ℝ (fun z' => d10 f z' (ev a) + d10 ψ z' (ev a) • f z') z :=
    fun a => (hf10 _ z).add ((hψ10 _ z).smul (hf z))
  have hd2 : ∀ a c, DifferentiableAt ℝ
      (fun z' => contr (dzb 0 c) (d10 f z' (ev a) + d10 ψ z' (ev a) • f z')) z :=
    fun a c => (contrR (dzb 0 c)).differentiableAt.comp z (hd a)
  have hd3 : ∀ a c, DifferentiableAt ℝ
      (fun z' => G a c • contr (dzb 0 c) (d10 f z' (ev a) + d10 ψ z' (ev a) • f z')) z :=
    fun a c => (hd2 a c).const_smul (G a c)
  have h2 : ∀ d, d01 (dbarAdjF G ψ f) z (ev d) =
      -∑ a, ∑ c, G a c • contr (dzb 0 c)
        (X a d + d01 (fun z' => d10 ψ z' (ev a)) z (ev d) • f z) := by
    intro d
    have e0 : dbarAdjF G ψ f = fun z' => -∑ a, ∑ c,
        G a c • contr (dzb 0 c) (d10 f z' (ev a) + d10 ψ z' (ev a) • f z') := rfl
    rw [e0, d01_neg, d01_sum _ (fun a _ => DifferentiableAt.fun_sum fun c _ => hd3 a c)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d01_sum _ (fun c _ => hd3 a c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [d01_const_smul _ (hd2 a c), dbar_contraction_comm _ (hd a),
      dbar_add_vector (F := fun z' => d10 f z' (ev a)) (G := fun z' => d10 ψ z' (ev a) • f z')
        (hf10 _ z) ((hψ10 _ z).smul (hf z)), d01_smul (φ := fun z' => d10 ψ z' (ev a)) (hψ10 _ z) (hf z), hmix]
    simp only [hX]
    congr 2
    abel
  have h3 : dbarF (dbarAdjF G ψ f) z =
      -(∑ a, ∑ c, ∑ d, G a c • wedge (dzb 0 d) (contr (dzb 0 c) (X a d))) -
      ∑ a, ∑ c, ∑ d, (G a c * d01 (fun z' => d10 ψ z' (ev a)) z (ev d)) •
        wedge (dzb 0 d) (contr (dzb 0 c) (f z)) := by
    rw [dbarF]
    simp only [h2, wedge_neg, wedge_finsum, wedge_smul, contr_add, contr_smul, wedge_add,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_add, mul_smul]
  have h4 : (∑ a, ∑ c, ∑ d, G a c • wedge (dzb 0 d) (contr (dzb 0 c) (X a d))) +
      ∑ a, ∑ c, ∑ d, G a c • contr (dzb 0 c) (wedge (dzb 0 d) (X a d)) =
      ∑ a, ∑ c, G a c • X a c := by
    simp only [← Finset.sum_add_distrib, ← smul_add, anticomm, ← Finset.smul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h1, h3, ← h4]
  abel
end GlobalTheory.TorsionForm.FlatAcyc.Cross
