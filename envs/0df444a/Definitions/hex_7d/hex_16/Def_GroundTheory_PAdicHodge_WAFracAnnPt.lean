-- Prove2me | Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
-- name    : GroundTheory_PAdicHodge_WAFracAnnPt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:37:49.022008+00:00
-- url     : https://prove2.me/theorems/7d16ec40-51c1-5951-aca0-23d6dfc503cd
-- title:
--   WAFrac Ann Pt
-- statement:
--   Definitions and structural lemmas for WAFrac Ann Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
def ξAnn (ξ : T.int) : T.Ann ρ0 σ0 := T.coeAnn ⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
def ptAnnRad : AnnRad ρ0 σ0 := ⟨T.ptRad ξ, hr⟩
def coreEval : T.AnnCore ρ0 σ0 →+* T.UntiltField hξ := T.ptEvalEconOf hξ hr.2
theorem norm_coreEval_le (b : T.AnnCore ρ0 σ0) :
    ‖T.coreEval hξ hr b‖ ≤ gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) (T.ptAnnRad hr) :=
  T.norm_ptEvalB_le hξ (T.convergesAt_coreVal b (T.ptAnnRad hr))
theorem uniformContinuous_coreEval : UniformContinuous (T.coreEval hξ hr) :=
  LipschitzWith.uniformContinuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
    refine (T.norm_coreEval_le hξ hr (a - b)).trans ?_
    rw [dist_annCore]
    exact T.gaussNorm_coreVal_le (a - b) (T.ptAnnRad hr))
def annEval : T.Ann ρ0 σ0 →+* T.UntiltField hξ :=
  Completion.extensionHom (T.coreEval hξ hr) (T.uniformContinuous_coreEval hξ hr).continuous
end TeichLift
end GroundTheory.PAdicHodge


