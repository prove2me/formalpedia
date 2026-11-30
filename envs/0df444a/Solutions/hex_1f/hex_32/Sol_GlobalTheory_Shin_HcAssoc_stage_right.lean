-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.stage_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:09.631994+00:00
-- url     : https://prove2.me/submissions/5750a1b1-14a7-4b0f-bb70-41df879ff3f6

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_be.hex_36.Thm_GlobalTheory_Shin_HcAssoc_hcT_conj
import Theorems.hex_26.hex_f8.Thm_GlobalTheory_Shin_HcAssoc_hcT_sum
import Theorems.hex_67.hex_8b.Thm_GlobalTheory_Shin_HcAssoc_hcT_smul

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
theorem _root_.solution [Fintype F] {a m n : ℕ} (hn : n = a + m) (k : ℂ) (φ Fm : GL (Fin m) F → ℂ)
    (α : GL (Fin a) F → ℂ) (hF : ∀ u, Fm u = k * ∑ h : GL (Fin m) F, φ (h⁻¹ * u * h)) (x : GL (Fin n) F) :
    hcT a m (fun u v => α u * Fm v) n x =
      k * (Nat.card (GL (Fin m) F) : ℂ) * hcT a m (fun u v => α u * φ v) n x := by
  have e : (fun (u : GL (Fin a) F) (v : GL (Fin m) F) => α u * Fm v) =
      fun u v => ∑ h : GL (Fin m) F, k * (α ((1 : GL (Fin a) F)⁻¹ * u * 1) * φ (h⁻¹ * v * h)) := by
    funext u v
    rw [hF]
    simp [Finset.mul_sum, Finset.sum_mul, mul_left_comm]
  rw [e, hcT_sum]
  rw [Finset.sum_congr rfl fun h _ =>
    (show hcT a m (fun u v => k * (α ((1 : GL (Fin a) F)⁻¹ * u * 1) * φ (h⁻¹ * v * h))) n x =
      k * hcT a m (fun u v => α u * φ v) n x from
      (hcT_smul k _ x).trans (congrArg _ (hcT_conj hn (fun u v => α u * φ v) 1 h x)))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring
end GlobalTheory.Shin.HcAssoc
