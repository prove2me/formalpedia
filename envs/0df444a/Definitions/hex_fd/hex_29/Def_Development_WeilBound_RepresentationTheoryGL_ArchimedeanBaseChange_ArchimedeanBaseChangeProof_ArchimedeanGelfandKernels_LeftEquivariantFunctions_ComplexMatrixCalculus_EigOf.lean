-- Prove2me | Definitions.hex_fd.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:33.351263+00:00
-- url     : https://prove2.me/theorems/fd29a28d-ce85-5cff-a5ae-faf16d51276f
-- title:
--   Eig Of
-- statement:
--   Definitions and structural lemmas for Eig Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/EigOf.lean

import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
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
open scoped Kronecker ContDiff ComplexConjugate
namespace PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def TDOf : Prop := Avg → HbOrtho → SwapLaws → MatrixFrechetDerivativeAtZero → WedgeDer → ∀ (n : ℕ) (lam : Fin n → ℤ),
  lefT n lam * (∑ p, lefε n lam (hb p) * fderiv ℝ (lefFr n lam) 1 (hb p)) =
    -((∑ p, lefε n lam (hb p) * fderiv ℝ (lefFr n lam) 1 (hb p)) * lefT n lam)
def EigOf : Prop := Avg → GamMul → RmLaws → RmHol → RmAnti → EigProd → EigLocal → ∀ (n : ℕ) (lam : Fin n → ℤ),
  Antitone lam → ∀ w : EV n lam, IsEig (infOf lam) fun x => lefFr n lam x⁻¹ (lefS n lam 0 w)
end PositivityTheory.RgBcC


