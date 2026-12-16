-- Prove2me | Definitions.hex_f3.hex_a2.Def_Chemotaxis_Paper1_WaveNegativeSelfStepSchauder
-- name    : Chemotaxis_Paper1_WaveNegativeSelfStepSchauder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:59.033764+00:00
-- url     : https://prove2.me/theorems/f3a2b885-14dc-5cf4-a731-c88ca124978f
-- title:
--   Regular lower-pinned profiles and the implicit self-step
-- statement:
--   The regular profile class consists of $C^1$ functions $u\colon\mathbb R\to\mathbb R$ in the monotone barrier class with parameters $\kappa$ and $M$, pinned from below by $\phi$ and subject to the common spatial bound
--   $$
--   |u(x)-u(y)|\le L|x-y|\qquad\text{for all }x,y\in\mathbb R.
--   $$
--   Auxiliary facts give membership in the underlying monotone barrier class and recover this spatial bound. When $L\ge0$, a regular profile supplies the previous-iterate data for the fixed-source construction, including continuity, nonnegativity, and the upper barrier bound. With $\kappa=\kappa(c)$, $M=1$, the prescribed lower barrier, and the prescribed common modulus, the self-step selects the exact whole-line Green solution with both the frozen profile and the previous iterate equal to $u$. The resulting map is defined on all real-valued profiles on $\mathbb R$.
--
--   The regular class supplies the spatial modulus used in the fixed-source construction and the differentiability used in the derivative maximum principle. The Schauder construction uses the self-step only on this class.
-- source:
--   Chemotaxis/Paper1/WaveNegativeSelfStepSchauder.lean, lines 23-145, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fb.hex_44.Def_Chemotaxis_Paper1_WaveNegativePinnedSchauder
import Definitions.hex_81.hex_ac.Def_Chemotaxis_Paper1_WaveUniformModulusTrap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Lower-pinned profiles with the common spatial modulus needed by the
fixed-source construction and enough regularity for the Route-A derivative
maximum principle. -/
structure InLowerPinnedC1UniformModulusMonotoneTrap
    (κ M L : ℝ) (φ u : ℝ → ℝ) : Prop where
  pinned : InLowerPinnedUniformModulusMonotoneTrap κ M L φ u
  contDiff_one : ContDiff ℝ 1 u
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
namespace InLowerPinnedC1UniformModulusMonotoneTrap
variable {κ M L : ℝ} {φ u : ℝ → ℝ}
theorem bare
    (h : InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    InMonotoneWaveTrapSet κ M u :=
  h.pinned.uniformTrap.bare
theorem modulus
    (h : InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    ∀ x y, |u x - u y| ≤ L * |x - y| :=
  h.pinned.uniformTrap.modulus
end InLowerPinnedC1UniformModulusMonotoneTrap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The old-profile data used by the fixed-source Green construction follows
directly from the regular trap. -/
def paperFixedSourceOldData_of_C1UniformTrap
    {κ M L : ℝ} {φ u : ℝ → ℝ}
    (hL : 0 ≤ L)
    (hu : InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    PaperFixedSourceOldData κ M u :=
  { cont := hu.bare.trap.cunif_bdd.1
    nonneg := hu.bare.nonneg
    le_barrier := hu.bare.le_upperBarrier
    L := L
    L_nonneg := hL
    local_lip := fun x y _ => hu.modulus x y }
/-- Select the exact whole-line Green solution of the cross-frozen implicit
step with frozen profile and old profile both equal to `u`. -/
noncomputable def paperNegativePinnedSelfStepData
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D)
    {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u) :
    PaperLocalFixedStepData
      p c s.lam 1 (kappa c) s.Λ s.B u u := by
  let oldData : PaperFixedSourceOldData (kappa c) 1 u :=
    paperFixedSourceOldData_of_C1UniformTrap
      (paperNegativePinnedOrbitModulus_nonneg s) hu
  let holderKernel :=
    paperFixedSourceMap_holder_kernel_of_oldData
      (p := p) (c := c) (lam := s.lam) (M := 1) (κ := kappa c)
      (B := s.B) (u := u) (Z := u)
      s.hlam s.hrpκ s.hrmκ s.hκ.le one_pos s.hB hu.bare.trap oldData
  let H : ℝ := Classical.choose holderKernel
  exact Classical.choose
    (paperLocalFixedStepData_exists_of_oldData
      p (c := c) (lam := s.lam) (M := 1) (κ := kappa c) (Λ := s.Λ)
      (B := s.B) (H := H) (u := u) (Z := u)
      s.hlam s.hrpκ s.hrmκ s.hκ one_pos s.hB hu.bare oldData
      s.sourceScalar le_rfl s.barrier s.hΛ)
/-- Totalized selected self-step map.  Schauder only uses the branch where the
parameter belongs to the regular trap. -/
noncomputable def paperNegativePinnedSelfStepMap
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    (ℝ → ℝ) → ℝ → ℝ :=
  fun u => by
    classical
    exact if hu : InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u then
      (paperNegativePinnedSelfStepData s hu).fixed.W
    else upperBarrier (kappa c) 1
end Chemotaxis.Paper1
end
end


