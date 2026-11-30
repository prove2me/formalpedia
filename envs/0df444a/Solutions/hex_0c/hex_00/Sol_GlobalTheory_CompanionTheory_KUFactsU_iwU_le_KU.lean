-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KUFactsU.iwU_le_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:29:52.472383+00:00
-- url     : https://prove2.me/submissions/4a1abef2-4920-4461-a058-b7990bc6aadd

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Theorems.hex_91.hex_40.Thm_GlobalTheory_CompanionTheory_KUFactsU_iwGL_entries
import Theorems.hex_ae.hex_6c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_GLint
import Theorems.hex_d1.hex_1c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_KU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUFactsU
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.CompanionTheory.KUFactsU
theorem _root_.solution (σ : L →+* L) (n : ℕ) : IwU σ n ≤ KU σ n := by
  intro x hx
  have hx' : (x : GL (Fin n) L) ∈ IwGL L n := Subgroup.mem_subgroupOf.1 hx
  have hxi : ((x : GL (Fin n) L))⁻¹ ∈ IwGL L n := inv_mem hx'
  have hmem : x ∈ ((KU σ n : Subgroup (GU σ n)) : Set (GU σ n)) := by
    rw [GlobalTheory.LFun.IntPtsUnitary.coe_KU, Set.mem_preimage, GlobalTheory.LFun.IntPtsUnitary.coe_GLint]
    exact ⟨fun i j => iwGL_entries hx' i j, fun i j => iwGL_entries hxi i j⟩
  exact hmem
end GlobalTheory.CompanionTheory.KUFactsU
