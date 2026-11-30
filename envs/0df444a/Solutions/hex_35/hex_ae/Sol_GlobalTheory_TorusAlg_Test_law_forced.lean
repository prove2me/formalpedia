-- Prove2me | solution 1 for GlobalTheory.TorusAlg.Test.law_forced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:49.324077+00:00
-- url     : https://prove2.me/submissions/e0ee593e-ffb7-4d3c-a591-b6685e2bf234

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Theorems.hex_ec.hex_b8.Thm_GlobalTheory_TorusAlg_Test_exists_chart
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_TorusAlg_frame_eq_autFactor_mul
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
open GlobalTheory GlobalTheory.TorusAlg GlobalTheory.TorusAlg.Test
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ}
  {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left}
namespace GlobalTheory.TorusAlg.Test
theorem _root_.solution (hL : L.IsLB) (u : HolUnif A L g) (th : L.Sec)
    (hs : τ.IsSymm) (ha : ∀ i, a i = 0 ∨ a i = 1 / 2) (hb : ∀ i, b i = 0 ∨ b i = 1 / 2)
    (hΛ : ∀ z, z ∈ u.Λ ↔ ∃ m n : Fin g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)))
    (hth : u.IsFn th (thetaChar τ a b)) (n : ℕ) (s : (lbPow L n).Sec) (θ : (Fin g → ℂ) → ℂ)
    (hθ : u.IsFnPow n s θ) (k k' : Fin g → ℤ) (z : Fin g → ℂ) (h0 : thetaChar τ a b z ≠ 0) :
    θ (z + τ *ᵥ ofIntVec k + ofIntVec k') =
      autFactor (fun i => (a i).re) (fun i => (b i).re) τ k k' z ^ n * θ z := by
  obtain ⟨i, hi⟩ := exists_chart hL (u.ex z).left
  have hl : u.ex (τ *ᵥ ofIntVec k + ofIntVec k') = 1 := (u.ker _).2 ((hΛ _).2 ⟨k', k, add_comm _ _⟩)
  have he : u.ex (z + τ *ᵥ ofIntVec k + ofIntVec k') = u.ex z := by
    rw [add_assoc, u.ex_add, hl, _root_.mul_one]
  have hi' : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (lbPow L n).U (fun _ => i) :=
    fun w hw => Set.mem_iInter.2 fun _ => hi hw
  have h1 := hθ (fun _ => i) z hi'
  have h2 := hθ (fun _ => i) (z + τ *ᵥ ofIntVec k + ofIntVec k') (by rw [he]; exact hi')
  rw [he, h1] at h2
  have hf := frame_eq_autFactor_mul u th hs ha hb hΛ hth k k' i z hi h0
  have hne := u.fr_ne i (z + τ *ᵥ ofIntVec k + ofIntVec k') (by rw [he]; exact hi)
  rw [hf, mul_pow] at h2
  apply mul_right_cancel₀ (pow_ne_zero n hne)
  rw [← h2]; ring
end GlobalTheory.TorusAlg.Test
