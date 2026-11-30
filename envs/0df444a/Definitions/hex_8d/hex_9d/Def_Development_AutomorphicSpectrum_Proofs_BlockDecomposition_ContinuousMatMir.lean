-- Prove2me | Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:02.546554+00:00
-- url     : https://prove2.me/theorems/8d9d39cd-8782-52ea-901a-b01c5f5a9686
-- title:
--   Continuous Mat Mir
-- statement:
--   Definitions and structural lemmas for Continuous Mat Mir, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMatMir.lean

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Theorems.hex_66.hex_61.Thm_GlobalTheory_BZMir_MirU_le_Mir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
namespace GlobalTheory.CompanionTheory.BZPhiPhi
variable (k : Type) [Field k]
def rowQ (n : ℕ) (g : Mir k (n + 1)) : Fin (n + 1) → k :=
  fun j => ((g : GL (Fin (n + 2)) k) : Matrix (Fin (n + 2)) (Fin (n + 2)) k) (Fin.castSucc (Fin.last n)) (Fin.castSucc j)
def colQ (n : ℕ) (g : Mir k (n + 1)) : Fin (n + 1) → k :=
  fun i => ((g : GL (Fin (n + 2)) k) : Matrix (Fin (n + 2)) (Fin (n + 2)) k) (Fin.castSucc i) (Fin.last (n + 1))
def unipM (n : ℕ) : Multiplicative (Fin (n + 1) → k) →* Mir k (n + 1) :=
  (unip k (n + 1)).codRestrict (Mir k (n + 1)) (fun v => MirU_le_Mir k (n + 1) ⟨v, rfl⟩)
end GlobalTheory.CompanionTheory.BZPhiPhi
namespace GlobalTheory.CompanionTheory.BZPhiPhi
variable (k : Type) [Field k]
end GlobalTheory.CompanionTheory.BZPhiPhi
namespace GlobalTheory.CompanionTheory.BZPhiPhi
section Top
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Top
end GlobalTheory.CompanionTheory.BZPhiPhi
end


