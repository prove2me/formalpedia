-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.hc_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:00:48.589419+00:00
-- url     : https://prove2.me/submissions/c512ad83-50e5-455c-a775-de80a6d69639

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_67.hex_ca.Thm_GlobalTheory_Shin_HcAssoc_hc_eq
import Theorems.hex_29.hex_24.Thm_P2M_GlobalTheory_Shin_HcAssoc_hc_eq__f863e2962258
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_Shin_HcAssoc_stage_left
import Theorems.hex_1f.hex_32.Thm_GlobalTheory_Shin_HcAssoc_stage_right
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_Shin_HcAssoc_parabolicDiagonalBlocksProduct_assoc
import Theorems.hex_14.hex_27.Thm_GlobalTheory_Shin_HcAssoc_const_eq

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
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a b c n : ℕ) (α : GL (Fin a) F → ℂ)
    (β : GL (Fin b) F → ℂ) (γ : GL (Fin c) F → ℂ), IsCl α → IsCl β → IsCl γ → n = a + b + c →
      hc (a + b) c (hc a b α β (a + b)) γ n = hc a (b + c) α (hc b c β γ (b + c)) n := by
  intro F _ _ a b c n α β γ _ _ _ hn
  have := Fintype.ofFinite F
  funext x
  rw [hc_eq (a + b) c, hc_eq a (b + c),
    stage_left hn _ (blk0 a b α β (a + b)) _ γ (hc_eq' a b α β (a + b)) x,
    stage_right (by omega : n = a + (b + c)) _ (blk0 b c β γ (b + c)) _ α (hc_eq' b c β γ (b + c)) x]
  have hs : hcT (a + b) c (fun u v => blk0 a b α β (a + b) u * γ v) n x =
      hcT a (b + c) (fun u v => α u * blk0 b c β γ (b + c) v) n x := by
    show ∑ y : GL (Fin n) F, blk0 (a + b) c (blk0 a b α β (a + b)) γ n (y⁻¹ * x * y) =
      ∑ y : GL (Fin n) F, blk0 a (b + c) α (blk0 b c β γ (b + c)) n (y⁻¹ * x * y)
    exact Finset.sum_congr rfl fun y _ => parabolicDiagonalBlocksProduct_assoc hn α β γ _
  rw [hs]
  exact const_eq hn _
end GlobalTheory.Shin.HcAssoc
