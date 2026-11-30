-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.mem_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:45.551159+00:00
-- url     : https://prove2.me/submissions/0f31589b-f15d-45cf-8062-5e8180811469

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_4e.hex_59.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {χ : F → Ω} {i : Fin n} {g : (Fin n → F) → Ω} :
    g ∈ charSub χ i ↔ ∃ c : Ω, c • (fun x : Fin n → F => χ (x i)) - g ∈ vanSub Ω F n ((i : ℕ) + 1) := by
  rw [charSub, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact ⟨c, by simpa using hu⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, Submodule.neg_mem _ hc, _,
      Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _), by simp⟩
end PositivityTheory.Xgn.KernelLatticeBaseChange
