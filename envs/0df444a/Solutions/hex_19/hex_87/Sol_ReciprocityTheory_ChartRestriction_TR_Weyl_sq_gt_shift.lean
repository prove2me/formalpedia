-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sq_gt_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:08:32.86451+00:00
-- url     : https://prove2.me/submissions/783694fc-f736-4125-87ec-ce10731ba314

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_80.hex_6b.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqCharA
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Theorems.hex_82.hex_e9.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sq_wsum_add
import Theorems.hex_f7.hex_a3.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sq_shiftEmb_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {K : Type*} [Field K] : ∀ (n : ℕ) (lam : Fin n → ℤ) (c : ℤ) (t : Fin n → K),
    (∀ i, t i ≠ 0) → gtChar n (fun i => lam i + c) t = (∏ i, t i) ^ c * gtChar n lam t := by
  intro n
  induction n with
  | zero => intro lam c t _; simp [gtChar]
  | succ n ih =>
    intro lam c t ht
    have himg : interl (fun i => lam i + c) = (interl lam).map (sq_shiftEmb c) := by
      ext mu
      simp only [mem_map, sq_mem_interl, sq_shiftEmb_apply]
      constructor
      · intro h
        refine ⟨fun i => mu i - c, fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩, ?_⟩
        funext i
        ring
      · rintro ⟨a, ha, rfl⟩ i
        exact ⟨by linarith [(ha i).1], by linarith [(ha i).2]⟩
    rw [gtChar, gtChar, himg, sum_map, mul_sum]
    refine sum_congr rfl fun mu _ => ?_
    rw [sq_shiftEmb_apply, ih mu c _ (fun i => ht _), sq_wsum_add, sq_wsum_add, Fin.prod_univ_castSucc, mul_zpow]
    have e : wsum lam + ((n + 1 : ℕ) : ℤ) * c - (wsum mu + (n : ℤ) * c) = (wsum lam - wsum mu) + c := by
      push_cast; ring
    rw [e, zpow_add₀ (ht _)]
    ring
end ReciprocityTheory.ChartRestriction.TR.Weyl
