-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:26:26.189157+00:00
-- url     : https://prove2.me/submissions/94a1b2c6-5034-4eef-890b-917d805893e1

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_06.hex_98.Thm_GlobalTheory_Shin_HcAssoc_inPar_one
import Theorems.hex_f6.hex_ba.Thm_GlobalTheory_Shin_HcAssoc_par_parG
import Theorems.hex_23.hex_29.Thm_GlobalTheory_Shin_HcAssoc_card_left
import Theorems.hex_d6.hex_83.Thm_GlobalTheory_Shin_HcAssoc_card_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution [Finite F] {a b c n : ℕ} (hn : n = a + b + c) (S : ℂ) :
    (Nat.card {p : GL (Fin n) F // InPar (a + b) p} : ℂ)⁻¹ *
      ((Nat.card {p : GL (Fin (a + b)) F // InPar a p} : ℂ)⁻¹ * (Nat.card (GL (Fin (a + b)) F) : ℂ) * S) =
    (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
      ((Nat.card {p : GL (Fin (b + c)) F // InPar b p} : ℂ)⁻¹ * (Nat.card (GL (Fin (b + c)) F) : ℂ) * S) := by
  have hq1 := card_left (F := F) hn
  have hq2 := card_right (F := F) hn
  rw [Nat.card_congr (Equiv.subtypeEquivRight (par_parG hn))] at hq1
  set Q := Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)}
  set A := Nat.card {p : GL (Fin n) F // InPar (a + b) p}
  set B := Nat.card {p : GL (Fin (a + b)) F // InPar a p}
  set C := Nat.card {p : GL (Fin n) F // InPar a p}
  set D := Nat.card {p : GL (Fin (b + c)) F // InPar b p}
  set X := Nat.card (GL (Fin (a + b)) F)
  set Y := Nat.card (GL (Fin (b + c)) F)
  have hA : 0 < A := @Nat.card_pos _ ⟨⟨1, inPar_one _ _⟩⟩ _
  have hB : 0 < B := @Nat.card_pos _ ⟨⟨1, inPar_one _ _⟩⟩ _
  have hC : 0 < C := @Nat.card_pos _ ⟨⟨1, inPar_one _ _⟩⟩ _
  have hD : 0 < D := @Nat.card_pos _ ⟨⟨1, inPar_one _ _⟩⟩ _
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hq2
    exact (Nat.mul_pos hD hC).ne' hq2.symm
  have hXY : X * C * D = Y * A * B := by
    apply Nat.eq_of_mul_eq_mul_left hQ
    rw [show Q * (X * C * D) = (Q * X) * (C * D) by ring, hq1,
      show Q * (Y * A * B) = (Q * Y) * (A * B) by ring, hq2]
    ring
  have hXYc : (X : ℂ) * C * D = Y * A * B := by exact_mod_cast hXY
  have hA' : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
  have hB' : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hC' : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.ne'
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  field_simp
  linear_combination S * hXYc
end GlobalTheory.Shin.HcAssoc
