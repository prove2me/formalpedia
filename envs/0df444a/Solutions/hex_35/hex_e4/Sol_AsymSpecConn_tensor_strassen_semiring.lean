-- Prove2me | solution 1 for AsymSpecConn.tensor_strassen_semiring
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:47:25.433161+00:00
-- url     : https://prove2.me/submissions/0d9c9ed3-9de2-42db-8a37-c11b8c46fd18

import Mathlib
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_ca.hex_9e.Def_AsymSpecConn_IsStrassenSemiring
import Definitions.hex_aa.hex_c5.Def_AsymSpecConn_tensorPreorder

set_option autoImplicit false

open AsymSpecConn

theorem solution (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) :
    IsStrassenSemiring (MME.TensorQ F k) (tensorPreorder F hk) := by
  let P := MME.TensorQ.tensorStrassen F k hk
  refine ⟨fun s t u h => P.add_right s t h u, fun s t u h => P.mul_right s t h u,
    fun m n => P.nat_order_embedding m n, ?_⟩
  intro s t _hs ht
  obtain ⟨n, hn⟩ := P.upper_archimedean s
  have h1t : P.le 1 t := (P.lower_archimedean t).resolve_left ht
  refine ⟨max n 1, le_max_right _ _, ?_⟩
  have h2 : P.le (n : MME.TensorQ F k) ((max n 1 : ℕ) : MME.TensorQ F k) :=
    (P.nat_order_embedding _ _).2 (le_max_left _ _)
  have h3 := P.mul_right 1 t h1t ((max n 1 : ℕ) : MME.TensorQ F k)
  rw [one_mul, mul_comm] at h3
  exact P.le_trans _ _ _ hn (P.le_trans _ _ _ h2 h3)

