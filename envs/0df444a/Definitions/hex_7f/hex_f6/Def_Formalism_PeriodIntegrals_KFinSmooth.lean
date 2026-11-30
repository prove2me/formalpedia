-- Prove2me | Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
-- name    : Formalism_PeriodIntegrals_KFinSmooth
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T21:29:54.243824+00:00
-- url     : https://prove2.me/theorems/7ff6ab85-f24e-4cf3-8119-7558beb0e8ae
-- title:
--   KFin Smooth
-- statement:
--   Definitions and structural lemmas for KFin Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/KFinSmooth.lean

import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI
open PI.UpqRep
def KFinSmooth : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)), IsHCParam lam → IsDSHpk k r ε lam σ →
    ∀ v : H, IsKFinHpk (k := k) (r := r) σ v → v ∈ smoothVecs (k := k) (r := r) σ
end PI


