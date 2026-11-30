-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.scZ_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:53:47.777136+00:00
-- url     : https://prove2.me/submissions/7b68f610-e309-4807-ac6c-b0c8e715a24b

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_ba.hex_ff.Thm_GlobalTheory_TorsionForm_FibreSq_base_ne
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_TorsionForm_FibreSq_contr_wedge_of_ne
import Theorems.hex_55.hex_e4.Thm_GlobalTheory_TorsionForm_FibreSq_connFormL_wedge
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_6b.hex_cb.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_wedge
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (P : Pt E g) (k : Fin n × Bool × Bool) (w : Ext (n + n + g)) :
    scZ τ h β u P (scE n g (.inl k) w) = -scE n g (.inl k) (scZ τ h β u P w) := by
  obtain ⟨i, d, r⟩ := k
  have hi := base_ne (g := g) i d
  simp only [scE]
  generalize (if d then dtb g i else dt g i) = e at hi
  have h1 : ∀ j x, wedgeL j (wedgeL e x) = -wedgeL e (wedgeL j x) := fun j x =>
    FlatAcyc.wedge_wedge _ _ _
  have h2 : ∀ c x, contrL (dzb n c) (wedgeL e x) = -wedgeL e (contrL (dzb n c) x) := fun c x =>
    contr_wedge_of_ne (hi c) x
  simp only [scZ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    connFormL_wedge τ _ _ hi, h1, h2, map_sub, map_sum, map_add, map_smul, smul_neg,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  abel
end GlobalTheory.TorsionForm.FibreSq
