-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.multiplicative_inflation_h2_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:11.298648+00:00
-- url     : https://prove2.me/submissions/9790ae1a-c477-4e11-bf37-0c74c0727cc2

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_f4.hex_31.Def_ReciprocityTheory_GroupCohomology_FiveTerm
import Definitions.hex_15.hex_7c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KbarRepContAction
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Theorems.hex_ef.hex_bb.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_restricted_multiplicative_h1_subsingleton
import Theorems.hex_14.hex_6c.Thm_ReciprocityTheory_Coh_fiveTerm_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
open ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationRestrictionInvariants
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (N : Subgroup (GK p K)) [N.Normal] (hN : IsClosed (N : Set (GK p K)))
    (Q : TRep ℤ (GK p K ⧸ N)) (P : Pair Q (kbarT p K)) (hP : IsInvRep (kbarT p K) N Q P) :
    Function.Injective (P.hom.H 2) := by
  have hint : Algebra.IsIntegral K (PadicAlgCl p) := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  have hs := restricted_multiplicative_h1_subsingleton p K N
  obtain ⟨tg, -, hex⟩ := fiveTerm_holds ℤ (GK p K) (kbarT p K) N hN Q P hP ⊤
    (fun x => ⟨fun _ s c _ _ => Subsingleton.elim _ _, fun _ => Submodule.mem_top⟩)
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := (hex y).1 hy
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, map_zero]
end ReciprocityTheory.DiscreteGroups.LocalClassField
