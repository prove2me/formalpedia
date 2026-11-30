-- Prove2me | Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- name    : GroundTheory_PAdicHodge_WittLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:23.605861+00:00
-- url     : https://prove2.me/theorems/f042b680-a153-4110-8d9a-0a1a011453e1
-- title:
--   Witt Lift
-- statement:
--   Definitions and structural lemmas for Witt Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.PAdicHodge
namespace WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
section Perfect
variable [CommRing k] [CharP k p] [PerfectRing k p]
end Perfect
section Matrix
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
noncomputable def matOp (A : Matrix ι ι (𝕎 k)) (τ : 𝕎 k →+* 𝕎 k) :
    (ι → 𝕎 k) →+ (ι → 𝕎 k) where
  toFun x := A *ᵥ (fun i => τ (x i))
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero A
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    simp
def red (x : ι → 𝕎 k) : ι → k := fun i => (x i).coeff 0
variable {e : ℕ}
noncomputable def resOp (A : Matrix ι ι (𝕎 k)) (e : ℕ) : (ι → k) →+ (ι → k) where
  toFun x := A.map (fun a => a.coeff 0) *ᵥ (fun i => x i ^ p ^ e)
  map_zero' := by
    rw [← Matrix.mulVec_zero (A.map (fun a => a.coeff 0))]
    congr 1
    funext i
    simp [hp.out.ne_zero]
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    simp [add_pow_char_pow]
variable [PerfectRing k p]
end Matrix
section AlgClosed
variable [Field k] [IsAlgClosed k] [CharP k p] {ι : Type*} [Fintype ι] {e : ℕ}
end AlgClosed
end WittLift
end GroundTheory.PAdicHodge


