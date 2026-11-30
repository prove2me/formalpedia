-- Prove2me | Definitions.hex_be.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMat
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:22:49.292279+00:00
-- url     : https://prove2.me/theorems/be4a4c1e-5a39-537b-b6cd-b99df0962c22
-- title:
--   Sum Norm Sq Exp Herm Sub One Le Block Mat
-- statement:
--   Definitions and structural lemmas for Sum Norm Sq Exp Herm Sub One Le Block Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormSqExpHermSubOneLeBlockMat.lean

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CartanLip
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
section
variable {n : Type} [Fintype n] [DecidableEq n]
end
end GlobalTheory.CartanLip


