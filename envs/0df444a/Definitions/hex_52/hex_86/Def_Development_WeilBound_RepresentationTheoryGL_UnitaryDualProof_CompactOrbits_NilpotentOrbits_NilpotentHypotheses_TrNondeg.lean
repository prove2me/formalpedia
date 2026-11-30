-- Prove2me | Definitions.hex_52.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_TrNondeg
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_TrNondeg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:39:59.130396+00:00
-- url     : https://prove2.me/theorems/5286f8ba-1bec-5808-b93a-d71f2a231bd1
-- title:
--   Tr Nondeg
-- statement:
--   Definitions and structural lemmas for Tr Nondeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/TrNondeg.lean

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def qL {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Matrix (Fin n) (Fin n) k →ₗ[k] (Fin (Module.finrank k Z) → k) :=
  LinearMap.pi fun i => (Matrix.traceLinearMap (Fin n) k k) ∘ₗ
    LinearMap.mulLeft k (((Module.finBasis k Z i : Z) : Matrix (Fin n) (Fin n) k))
end PositivityTheory.RgUd.T.Nil.Asm


