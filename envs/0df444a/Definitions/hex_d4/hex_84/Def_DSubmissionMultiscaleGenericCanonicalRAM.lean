-- Prove2me | Definitions.hex_d4.hex_84.Def_DSubmissionMultiscaleGenericCanonicalRAM
-- name    : DSubmissionMultiscaleGenericCanonicalRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:37:45.319828+00:00
-- url     : https://prove2.me/theorems/d484e3fd-c0fe-5ba1-a113-0ae06f0dbb4f
-- title:
--   D module Submission.Multiscale.GenericCanonicalRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cc.hex_fc.Def_DSubmissionMultiscaleGenericSchedulerRAM
import Definitions.hex_f5.hex_9d.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAM
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_72.hex_2e.Def_DSubmissionMultiscaleGenericBatchRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The generic scheduled Walsh transform on canonical bit tapes

Generic-plan copy of AdaptiveNative/FlatMiddleCanonicalRAM.lean from the leader's proof tree (credit: original authors); only the boundary program is abstracted.

Only `scheduled_ok` mentions the traversal plan; the bit-reversal lemmas,
`direct_canonical` and `direct_ok` are reused from the original.
-/

namespace Multiscale.GenericCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Matrix
open AdaptiveDFT
open AdaptiveDFT.FlatMiddleCanonicalRAM (direct_canonical)
open AdaptiveDFT.FlatMiddleSchedulerRAM (capacity chunks peak RowWalsh)
open Multiscale.GenericSchedulerRAM (packet solve)
open AdaptiveDFT.AdaptiveAxisPassRAM (Signal ChildPort)
open Multiscale.GenericBatchRAM (Traversal)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open OAI.PowerSaving.RAM.Ty
noncomputable section

/-- Exact canonical output and charged work for the complete scheduled branch
of an arbitrary boundary program, with every physical traversal billed once. -/
theorem scheduled_ok {plan : Ty} (exec : GradeBoundaryLinkRAM.BoundaryProgram plan)
    (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : (Traversal plan).T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, ((GradeBoundaryLinkRAM.normalized exec).run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    ((solve exec).run h (tail,packet W B (2^low) S Q ((Binary.bits (low+tail)).tape v))).OK
      ((Binary.bits (low+tail)).tape (Binary.wal (Fin (low+tail)) *ᵥ v))
      (9000*(2^(low+tail)+1)+96*(2^(low+tail)+1)*(tail+1)+20+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  rw [←direct_canonical]
  exact (GenericSchedulerRAM.solve_rows exec h low tail W B S K cap Q ((Binary.bits (low+tail)).tape v)
    Y work hW hB hS hN rfl hcap hfinal ht hY).1

end
end Multiscale.GenericCanonicalRAM


