-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:59.437631+00:00
-- url     : https://prove2.me/submissions/672ee933-9d0a-4410-bf97-2260118fb888

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_60.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_int
import Theorems.hex_51.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_mem_oSpan_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End L V) {I : AddSubgroup V} {r : ℕ} {v : Fin r → V} (hv : IsOFamily ρ I v)
    {y : V} (hy : y ∈ I) : ∃ x, psi ρ v x = y := by
  set m := (oSpan ρ v).relIndex I with hm
  have hm0 : m ≠ 0 := hv.2.2
  have h1 : m • y ∈ oSpan ρ v := by
    have h := AddSubgroup.nsmul_index_mem ((oSpan ρ v).addSubgroupOf I) ⟨y, hy⟩
    rw [AddSubgroup.mem_addSubgroupOf] at h
    exact h
  obtain ⟨c, hc⟩ := (mem_oSpan_iff ρ v _).1 h1
  have hmE : (m : E) ≠ 0 := by exact_mod_cast hm0
  have hmL : (m : L) ≠ 0 := by exact_mod_cast hm0
  refine ⟨fun a => (m : E)⁻¹ * c a, ?_⟩
  have h2 : m • (fun a => (m : E)⁻¹ * c a) = fun a => (c a : E) := by
    funext a
    simp [nsmul_eq_mul, hmE]
  have h3 : m • psi ρ v (fun a => (m : E)⁻¹ * c a) = m • y := by
    rw [← map_nsmul, h2, psi_int hcard, hc]
  rw [← Nat.cast_smul_eq_nsmul L, ← Nat.cast_smul_eq_nsmul L] at h3
  exact smul_right_injective V hmL h3
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
