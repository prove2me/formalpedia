-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.selfDual_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:01.047713+00:00
-- url     : https://prove2.me/submissions/836f91a9-2eab-4b92-9ce8-503816afe452

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_da.hex_83.Thm_GlobalTheory_NormLevelCompare_traceForm_skew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
  [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
omit [Algebra K E] [IsScalarTower ℚ E W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution {h : W →ₗ[ℚ] W →ₗ[ℚ] E} (hh : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsHermitian h) {ξ : E}
    (hξ : IsCMField.complexConj E ξ = -ξ) (Λ : Submodule (𝓞 E) W) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsSelfDualLattice E (IndefiniteRowSideFullHecke.IdeleNormTraceForm.traceForm E ξ h) Λ ↔
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsSelfDualLattice (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ) Λ := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y =>
    iff_congr Iff.rfl (forall₂_congr fun x _ => ?_)
  change (∃ m : ℤ, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ x y = m) ↔ _
  rw [traceForm_skew hh hξ x y]
  exact ⟨fun ⟨m, hm⟩ => ⟨-m, by simp [hm]⟩, fun ⟨m, hm⟩ => ⟨-m, by simp [← hm]⟩⟩
end GlobalTheory.NormLevelCompare
