-- Prove2me | Definitions.hex_d6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PairNear
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PairNear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:43:09.112363+00:00
-- url     : https://prove2.me/theorems/d6c70d28-f38d-58a2-bfde-e94af075b538
-- title:
--   Pair Near
-- statement:
--   Definitions and structural lemmas for Pair Near, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/PairNear.lean

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_7c.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PdMapAdj
import Definitions.hex_2c.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicMat
import Definitions.hex_c9.hex_51.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpDiagMul
import Theorems.hex_e5.hex_27.Thm_UpperTheory_Reformulated_B_Qe40_up_diag_mul
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
theorem up_diag_mul {R : Type} [CommRing R] {X Y : M4 R} (hX : IsUp X) (hY : IsUp Y) (i : Fin 4) :
    (X * Y) i i = X i i * Y i i :=
  _root_.UpperTheory.Reformulated.B.Qe40.up_diag_mul hX hY i
theorem low_inv {R : Type} [CommRing R] {n : M4 R} (h : IsLow n) : adj n * n = 1 ∧ n * adj n = 1 := by
  have h1 : adj n * n = 1 := by
    have := h.1
    rwa [IsGSp, one_smul] at this
  exact ⟨h1, mul_eq_one_comm.1 h1⟩
def grChar {O Γ : Type} [CommRing O] [Group Γ] {Φ : Fr O Γ} {R : Type} [CommRing R] {a : O →+* R}
    (Q : PD Φ.ι Γ R) (h : Φ.IsPair a Q) (v : Φ.ι) (i : Fin 4) : Φ.Gv v →* R where
  toFun s := Q.ψ v i s
  map_one' := by
    show (adj (Q.n v) * Q.r 1 * Q.n v) i i = 1
    rw [map_one, mul_one, (low_inv (h.low v)).1, Matrix.one_apply_eq]
  map_mul' s t := by
    show (adj (Q.n v) * Q.r (s * t) * Q.n v) i i =
      (adj (Q.n v) * Q.r s * Q.n v) i i * (adj (Q.n v) * Q.r t * Q.n v) i i
    rw [← up_diag_mul (h.flag v s s.2) (h.flag v t t.2), map_mul]
    have e : adj (Q.n v) * Q.r s * Q.n v * (adj (Q.n v) * Q.r t * Q.n v) =
        adj (Q.n v) * Q.r s * (Q.n v * adj (Q.n v)) * Q.r t * Q.n v := by simp only [mul_assoc]
    rw [e, (low_inv (h.low v)).2]
    simp only [mul_assoc, one_mul]
def lin (p q : ℤ) : ℤ × ℤ →+ ℤ where
  toFun w := p * w.1 + q * w.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring


