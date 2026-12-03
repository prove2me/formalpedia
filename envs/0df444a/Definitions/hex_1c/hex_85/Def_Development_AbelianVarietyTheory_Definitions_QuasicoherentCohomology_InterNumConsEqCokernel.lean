-- Prove2me | Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
-- name    : Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:20.865456+00:00
-- url     : https://prove2.me/theorems/1c85bcdf-a2b9-52f4-a139-f6b37de351a4
-- title:
--   Inter Num Cons Eq Cokernel
-- statement:
--   Definitions and structural lemmas for Inter Num Cons Eq Cokernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
def cut (F : X.Modules) {M : LB X} (hM : M.IsLB) (σ : LB.Sec M) : twistZ F M (-1) ⟶ F :=
  Twist.mulSecOfEq F (Twist.zofSec σ) (neg_add_cancel 1) ≫ (Twist.twistZZeroIso F hM).inv
variable (k) {ι : Type} [Fintype ι]
end GlobalTheory.InterModel


