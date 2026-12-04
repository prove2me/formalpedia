-- Prove2me | Definitions.hex_aa.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremModels
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremModels
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:15:43.654903+00:00
-- url     : https://prove2.me/theorems/aacc46b4-8ace-528c-b43a-92bc6fdb0af8
-- title:
--   Main Theorem Models
-- statement:
--   Definitions and structural lemmas for Main Theorem Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
namespace Elliptic
noncomputable section
open NumberField Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
section ShortModel
variable {F F' : Type*} [Field F] [Field F']
variable [CharZero F]
def shortModel (j : F) : WeierstrassCurve F :=
  letI : DecidableEq F := Classical.decEq F
  letI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  (ofJ j).toShortNF • ofJ j
instance (j : F) : (shortModel j).IsElliptic := by
  unfold shortModel
  infer_instance
instance (j : F) : (shortModel j).IsShortNF := by
  unfold shortModel
  infer_instance
variable [CharZero F']
end ShortModel
section Models
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
end Models
end
end Elliptic
end GroundTheory.Global


