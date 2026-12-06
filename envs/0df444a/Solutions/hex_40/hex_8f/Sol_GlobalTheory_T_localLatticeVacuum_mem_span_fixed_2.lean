-- Prove2me | solution 2 for GlobalTheory.T.localLatticeVacuum_mem_span_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:25:51.541899+00:00
-- url     : https://prove2.me/submissions/c44b82ca-bdbc-420e-905d-10e3f1fa68bd

import Mathlib
import Definitions.hex_67.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalLatticeVacuumMemSpanFixed
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_3a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalLatticeVacuumMemSpanFixedStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_Hk3_locVac_mem_span_vac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ) (M : Type) [AddCommGroup M] [Module ℂ M]
    (ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M)
    (ω : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M), GlobalTheory.Hk3.LocPair ϖ σ q δ JS JT ψ ρ ω → ∀ s : M, GlobalTheory.Hk3.LocVac ρ s →
    Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ → ∀ w : M, GlobalTheory.Hk3.LocVac ρ w → w ∈ Submodule.span ℂ {s} := by
  first | exact @GlobalTheory.Hk3.locVac_mem_span_vac | exact GlobalTheory.Hk3.locVac_mem_span_vac | (intros; apply GlobalTheory.Hk3.locVac_mem_span_vac <;> assumption)
end _root_.GlobalTheory.T
