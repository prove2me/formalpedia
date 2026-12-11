-- Prove2me | Definitions.hex_3a.hex_40.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:27:44.941909+00:00
-- url     : https://prove2.me/theorems/3a40940f-3da4-50f8-b2f2-21d95afa39fa
-- title:
--   JArith
-- statement:
--   Definitions and structural lemmas for JArith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/JArith.lean

import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CharSingle
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
def NegOneNorm (D : Car) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ lam s : 𝓞 D.host.E, star (s : D.host.E) = (s : D.host.E) ∧
    star (lam : D.host.E) * (lam : D.host.E) = -1 + (m : D.host.E) * (s : D.host.E)
def mulO (N N' : ℕ) (r : D.host.E) : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N' where
  toFun z := fun τ i j => TaylorLogMetric.embT D τ r * z τ i j
  map_add' x y := by funext τ i j; exact mul_add _ _ _
  map_smul' c x := by funext τ i j; exact mul_left_comm _ _ _
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J


