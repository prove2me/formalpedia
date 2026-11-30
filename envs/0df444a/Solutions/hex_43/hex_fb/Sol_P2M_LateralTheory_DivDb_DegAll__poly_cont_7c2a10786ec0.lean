-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegAll__poly_cont_7c2a10786ec0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:52:43.922671+00:00
-- url     : https://prove2.me/submissions/ead2e5d4-8844-4154-8607-56105a4f98da

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
import Theorems.hex_a8.hex_95.Thm_P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegAll₂
open LateralTheory.DivDb
namespace LateralTheory.DivDb.DegAll₂
theorem _root_.solution {Γ K : Type} [TopologicalSpace Γ] [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {N : ℕ} {φ : Γ → Mat K N} (hφ : Continuous φ) (f : MP K N) :
    Continuous (fun g => MvPolynomial.aeval (fun p : Fin N × Fin N => φ g p.1 p.2) f) := by
  refine ((MvPolynomial.continuous_eval f).comp (entries_cont hφ)).congr ?_
  intro g
  rw [MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self]
  rfl
end LateralTheory.DivDb.DegAll₂
