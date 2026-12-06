-- Prove2me | solution 1 for GlobalTheory.SymChain.RowShift.extZ_add_row
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:05.996766+00:00
-- url     : https://prove2.me/submissions/ae1e035c-5967-49ae-9810-6061edc9f91d

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_SymChain_RowShift_exists_mem_iter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
theorem solution (hP : S.Pattern t) (j : ℕ) (q : Fin (s + 1)) (hq : q.val + 1 ≤ S.ρ)
    (w : Ix (Fin κ ⊕ Fin (s + 1)) t j → k) (hw : ∀ b, w b ∈ 𝒪[k])
    (h0 : ∀ l : Fin (s + 1), l.val ≤ q.val + 1 → w (.inl (.inr l)) = 0) (μ : kˣ →* ℂˣ) (hμ : IsTame μ)
    (M : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) t j) (Ix (Fin κ ⊕ Fin (s + 1)) t j) k) :
    extZ _ ((S.P.iter t S.μ S.tame j).rho μ) (M + vecMulVec (Pi.single (.inl (.inr q)) 1) w) =
      extZ _ ((S.P.iter t S.μ S.tame j).rho μ) M := by
  by_cases h : ∃ g ∈ (S.P.iter t S.μ S.tame j).J, g.val = M
  · obtain ⟨g, hg, rfl⟩ := h
    obtain ⟨g', e, er⟩ := exists_mem_iter S t hP j q hq w hw h0 μ hμ ⟨g, hg⟩
    rw [← e, extZ_coe, extZ_coe _ _ ⟨g, hg⟩, er]
  · rw [extZ_of_not _ _ h, extZ_of_not]
    rintro ⟨g, hg, e⟩
    obtain ⟨g', e', -⟩ := exists_mem_iter S t hP j q hq (-w) (fun b => neg_mem (hw b))
      (fun l hl => by simp [h0 l hl]) μ hμ ⟨g, hg⟩
    refine h ⟨g', g'.2, ?_⟩
    rw [e', e, vecMulVec_neg, add_neg_cancel_right]
