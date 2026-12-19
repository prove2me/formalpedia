-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:01.786152+00:00
-- url     : https://prove2.me/submissions/c2886847-d0a3-4c40-867b-1f77d9f67007

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Minimal deterministic statistical-test interface for the unchanged finite
message, verification, and hashing construction. The physical score adapter
proves every interface field from its literal acceptance rule. -/
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : KernelProtocol n m r q F)

theorem solution (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    P.goodAccepted z p ↔ P.accepted z f p ∧ P.guess z p = some z := by
  constructor
  · rintro ⟨hB, hg, hc⟩
    exact ⟨⟨hB, z, hg, rfl, hc⟩, hg⟩
  · rintro ⟨⟨hB, zhat, hg, _hv, hc⟩, hz⟩
    have he : zhat = z := Option.some.inj (hg.symm.trans hz)
    subst zhat
    exact ⟨hB, hz, hc⟩
