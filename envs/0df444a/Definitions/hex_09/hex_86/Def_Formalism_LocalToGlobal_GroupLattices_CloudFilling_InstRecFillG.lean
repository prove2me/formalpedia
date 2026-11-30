-- Prove2me | Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
-- name    : Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:44:21.111862+00:00
-- url     : https://prove2.me/theorems/0986da8a-cab1-5093-8346-ea07d866aee1
-- title:
--   Inst Rec Fill G
-- statement:
--   Definitions and structural lemmas for Inst Rec Fill G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Theorems.hex_7f.hex_8e.Thm_Formalism_L2_G_bsH_orb
import Theorems.hex_83.hex_f6.Thm_Formalism_L2_G_bsH_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}
def cutJ (D : D7) (j : ℕ) : ℕ := max 1 (min j D.R.m)
theorem cutJ_mem (D : D7) (j : ℕ) : 1 ≤ cutJ D j ∧ cutJ D j ≤ D.R.m := by
  have := D.R.two_le_m
  unfold cutJ
  omega
open Classical in

def offRec (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) : ℝ :=
  wj D (cutJ D j) (tauOf D z) - (if z.1 = false ∧ z.2 ∈ D.host.TT then (bL L z.2 : ℝ) else 0)
theorem offRec_top (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (hz : IsTopPl D z) :
    L.sc.b' / L.sc.x ≤ offRec L j z ∧ offRec L j z ≤ L.sc.b' / L.sc.x + L.etaSz := by
  have hz' : z.1 = false ∧ z.2 ∈ D.host.TT := hz
  have h0 : (D.eTau (tauOf D z) : D.R.GG) = D.R.tau1 z.2 := by
    rw [eTau_tauOf, ← plGG_false]
    congr 1
    exact Prod.ext hz'.1 rfl
  have h1 := L.win_top (cutJ D j) (cutJ_mem D j).1 (cutJ_mem D j).2 (tauOf D z) ⟨z.2, hz'.2⟩ h0
  have h2 : bL L z.2 = L.bT ⟨z.2, hz'.2⟩ := by unfold bL; rw [dif_pos hz'.2]
  unfold offRec
  rw [if_pos hz', h2]
  constructor <;> linarith [h1.1, h1.2]
theorem offRec_thin (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (hz : IsThinPl D z) :
    L.sc.w'' D.R.n ≤ offRec L j z ∧ offRec L j z ≤ L.sc.w'' D.R.n + L.etaSz := by
  have hz' : ¬ (z.1 = false ∧ z.2 ∈ D.host.TT) := hz.1
  have h1 := L.win_thin (cutJ D j) (cutJ_mem D j).1 (cutJ_mem D j).2 (tauOf D z)
    (by
      rw [eTau_tauOf]
      exact ⟨Formalism.MainNotions.Inhab.plGG_mem_Psi D z, fun h => hz.1 ((plGG_top_iff D z).1 h),
        fun h => hz.2 ((plGG_thick_iff D z).1 h)⟩)
  unfold offRec
  rw [if_neg hz', sub_zero]
  exact h1
theorem offRec_thick (L : SizeData₂ D) (j : ℕ) (z : Bool × HH D) (hz : IsThickPl D z) :
    L.sc.b ≤ offRec L j z ∧ offRec L j z ≤ L.sc.b + L.etaSz + 1 := by
  have ht : ¬ (z.1 = false ∧ z.2 ∈ D.host.TT) := fun h => by
    have h1 := h.1
    rw [hz.1] at h1
    exact Bool.noConfusion h1
  have h1 := L.win_thick (cutJ D j) (cutJ_mem D j).1 (cutJ_mem D j).2 (tauOf D z)
    (by rw [eTau_tauOf]; exact (plGG_thick_iff D z).2 hz)
  unfold offRec
  rw [if_neg ht, sub_zero]
  exact h1
def instRec (L : SizeData₂ D) (K : Consts) (Ce : ℝ) : Inst D L where
  bs := bsH D.R.toFrame
  bs_orb := bsH_orb D.R.toFrame
  bs_step := bsH_step D.R.toFrame
  off := offRec L
  off_top := offRec_top L
  off_thin := offRec_thin L
  off_thick := offRec_thick L
  kapI := fun p n' TT a b => sInf (kapISet L K p n' TT a b)
  ep := fun p => ⌈Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a⌉₊
end Formalism.L2.G


