-- Prove2me | Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:05:43.67887+00:00
-- url     : https://prove2.me/theorems/706481f8-712f-5427-a1f8-086c5ef4c2ba
-- title:
--   One Tmul
-- statement:
--   Definitions and structural lemmas for One Tmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/OneTmul.lean

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
namespace CrystallineSemistableComparison.HT.CoA
open Pb
variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] (θ : B →+* E)
def one {N : Type} [AddCommGroup N] [Module K N] {M H : Type 1} [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
    (lam : N →+ E) (hl : ∀ (k : K) n, lam (k • n) = θ (algebraMap K B k) * lam n) (e : H ≃ₗ[K] M) :
    N ⊗[K] M →+ (Module.Dual K H →+ E) :=
  TensorProduct.liftAddHom
    { toFun := fun n =>
        { toFun := fun x =>
            { toFun := fun φ => lam n * θ (algebraMap K B (φ (e.symm x)))
              map_zero' := by simp
              map_add' := fun _ _ => by simp [mul_add] }
          map_zero' := by ext; simp
          map_add' := fun _ _ => by ext; simp [mul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_mul] }
    (fun k n x => by
      ext φ
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hl, map_smul, smul_eq_mul, map_mul]
      ring)
end CrystallineSemistableComparison.HT.CoA


