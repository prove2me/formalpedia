-- Prove2me | Definitions.hex_2d.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:20:05.673463+00:00
-- url     : https://prove2.me/theorems/2d623ee6-b26d-5528-a476-407def440ee5
-- title:
--   Psi Bi Union
-- statement:
--   Definitions and structural lemmas for Psi Bi Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/PsiBiUnion.lean

import Definitions.hex_28.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousOnZpart
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
namespace PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
def psi (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (A : Set (Matrix (Fin n) (Fin n) k)) (h : Sp k n → ℂ)
    (p : Sp k n) : ℂ :=
  {q : Sp k n | q.1 ∈ CC Z}.indicator (fun q => A.indicator 1 (zpart Z q.1) * h (q.1 - zpart Z q.1, q.2)) p
def OO (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Sp k n) := {p | p.1 ∈ CC Z ∧ p.2 ≠ 0}
def tr (c : Matrix (Fin n) (Fin n) k) (p : Sp k n) : Sp k n := (p.1 + c, p.2)
end PositivityTheory.RgUd.TP.Nil.Fib2
end


