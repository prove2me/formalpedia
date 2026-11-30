-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.DerComap.derChar_eq_one_of_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:18.043152+00:00
-- url     : https://prove2.me/submissions/f1dd5cbe-809a-465b-8d0a-b04aa1111f25

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_mem_unipRad_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.BZNuPair.DerComap
theorem _root_.solution (ψ : AddChar k Circle) (u : derUnip k N (d 0))
    (hu : (u : GL (Fin N) k) ∈ unipRad k (stdBlocks d h)) : derChar k ψ N (d 0) u = 1 := by
  have hE := (mem_unipRad_iff d h).1 hu
  show Circle.toUnits _ = 1
  rw [Finset.sum_eq_zero, AddChar.map_zero_eq_one, map_one]
  intro p hp
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
  refine (hE p.1 p.2 (by omega)).trans (one_apply_ne fun e => ?_)
  rw [e] at h1
  omega
end GlobalTheory.CompanionTheory.BZNuPair.DerComap
