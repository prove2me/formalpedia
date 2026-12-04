-- Prove2me | Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:52.953321+00:00
-- url     : https://prove2.me/theorems/6db3ea97-209d-56e3-90d5-8f685907a3c6
-- title:
--   Last Side Log Bound
-- statement:
--   Definitions and structural lemmas for Last Side Log Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
namespace GlobalTheory.ColRows.LastSideProof
def ext {N : ℕ} (lam : DomWeight N) (i : ℕ) : ℤ := if h : i < N then lam.w ⟨i, h⟩ else 0
end GlobalTheory.ColRows.LastSideProof
namespace GlobalTheory.ColRows.LastSideProof
section Place
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (u : Word) (τ : X.Tau)
end Place
end GlobalTheory.ColRows.LastSideProof
namespace GlobalTheory.ColRows.LastSideProof
section Place2
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (hW : W.Ok) (u : Word) (τ : X.Tau)
include hW
end Place2
end GlobalTheory.ColRows.LastSideProof
namespace GlobalTheory.ColRows.LastSideProof
section Place3
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (hW : W.Ok) (u : Word) (τ : X.Tau)
include hW
end Place3
end GlobalTheory.ColRows.LastSideProof
namespace GlobalTheory.ColRows.LastSideProof
end GlobalTheory.ColRows.LastSideProof


