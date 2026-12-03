-- Prove2me | Definitions.hex_8a.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfSolApprox
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfSolApprox
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:25.550638+00:00
-- url     : https://prove2.me/theorems/8a09ca5d-85e7-5cba-9f18-9559f081b0e2
-- title:
--   RCocompact Pf Sol Approx
-- statement:
--   Definitions and structural lemmas for RCocompact Pf Sol Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfSolApprox.lean

import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
namespace Formalism.L2.SG.Pf.RationalApproximateSolutions
variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Field L]
def condMat (lv : ι → ℕ) (k : ℕ) (G G' : Matrix ι ι K) : Matrix ((ι × ι) ⊕ (ι × ι)) (ι × ι) K :=
  Matrix.of fun r q => Sum.elim (fun p : ι × ι => if lv p.2 < lv p.1 + k ∧ q = p then (1 : K) else 0)
    (fun p => if lv p.2 < lv p.1 + 1 then G' p.1 q.1 * G q.2 p.2 else 0) r
def matOf (z : ι × ι → L) : Matrix ι ι L := Matrix.of fun a b => z (a, b)
end Formalism.L2.SG.Pf.RationalApproximateSolutions
namespace Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Pf.RationalApproximateSolutions
end Formalism.L2.SG.TermOp.Vanish


