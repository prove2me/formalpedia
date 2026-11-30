-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:30.244237+00:00
-- url     : https://prove2.me/submissions/97abc81f-16de-4799-836d-f1eeca04cd74

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
omit [Fact p.Prime] [IsAlgClosed C] [CharZero C]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {N : Type} {M : Submodule R (N → C)} (hM : M ≤ intFun R N) {Q : Type} [CommRing Q] [Algebra R Q]
    (hs : Function.Surjective (algebraMap R Q)) (d : M →ₗ[R] Q) {K : N × N → C} (hK : K ∈ tens M M) :
    ∃ f ∈ M, ∀ x, ∃ (hx : (fun z => K (x, z)) ∈ M) (r : R), algebraMap R C r = f x ∧ d ⟨_, hx⟩ = algebraMap R Q r := by
  induction hK using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, hg, h, hh, rfl⟩ := h
    obtain ⟨s, hs⟩ := hs (d ⟨h, hh⟩)
    refine ⟨s • g, M.smul_mem s hg, fun x => ?_⟩
    obtain ⟨r, hr⟩ := hM hg x
    have e : (fun z => g x * h z) = r • h := by funext z; simp [Algebra.smul_def, hr]
    refine ⟨e ▸ M.smul_mem r hh, s * r, by simp [Algebra.smul_def, hr], ?_⟩
    have : (⟨fun z => g x * h z, e ▸ M.smul_mem r hh⟩ : M) = r • ⟨h, hh⟩ := Subtype.ext e
    rw [this, map_smul, ← hs, Algebra.smul_def, map_mul, mul_comm]
  | zero => exact ⟨0, M.zero_mem, fun x => ⟨M.zero_mem, 0, by simp, by rw [map_zero]; exact map_zero d⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, hf, ha⟩ := ha
    obtain ⟨f', hf', hb⟩ := hb
    refine ⟨f + f', M.add_mem hf hf', fun x => ?_⟩
    obtain ⟨h1, r, e1, e2⟩ := ha x
    obtain ⟨h1', r', e1', e2'⟩ := hb x
    exact ⟨M.add_mem h1 h1', r + r', by simp [e1, e1'], by rw [map_add, ← e2, ← e2', ← map_add]; rfl⟩
  | smul a b _ hb =>
    obtain ⟨f, hf, hb⟩ := hb
    refine ⟨a • f, M.smul_mem a hf, fun x => ?_⟩
    obtain ⟨h1, r, e1, e2⟩ := hb x
    exact ⟨M.smul_mem a h1, a * r, by simp [e1, Algebra.smul_def],
      by rw [map_mul, ← e2, ← Algebra.smul_def, ← map_smul]; rfl⟩
end PositivityTheory.Xgn.TestGroupPoint
