-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.quotRep4_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:51:27.897517+00:00
-- url     : https://prove2.me/submissions/7891e813-22fa-4540-94fc-f01f219fe2c5

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_1a.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsMaximalStableAvoiding
import Theorems.hex_9f.hex_ec.Thm_PositivityTheory_Rg_DzCount_quotRep4_mk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.Rg.DzCount
theorem _root_.solution (π : Representation ℂ G V) (M : Submodule ℂ V) (hM : ∀ g, ∀ v ∈ M, π g v ∈ M) (x₀ : V)
    (hgen : ∀ N : Submodule ℂ V, (∀ g, ∀ v ∈ N, π g v ∈ N) → x₀ ∈ N → N = ⊤) (hx₀ : x₀ ∉ M)
    (hmax : ∀ N : Submodule ℂ V, (∀ g, ∀ v ∈ N, π g v ∈ N) → x₀ ∉ N → M ≤ N → N = M) :
    (quotRep4 π M hM).IsIrreducible := by
  have hne : (Submodule.Quotient.mk x₀ : V ⧸ M) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  refine { toNontrivial := ⟨⊥, ⊤, fun h => hne ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have h1 : (Submodule.Quotient.mk x₀ : V ⧸ M) ∈ (⊤ : Subrepresentation (quotRep4 π M hM)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  · let N : Submodule ℂ V := S.toSubmodule.comap M.mkQ
    have hNst : ∀ g, ∀ v ∈ N, π g v ∈ N := fun g v hv => by
      show Submodule.Quotient.mk (π g v) ∈ S.toSubmodule
      rw [← quotRep4_mk π M hM]
      exact S.apply_mem_toSubmodule g hv
    by_cases hx : x₀ ∈ N
    · right
      have hN := hgen N hNst hx
      refine Subrepresentation.ext (eq_top_iff.2 fun q _ => ?_)
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have : v ∈ N := by rw [hN]; exact Submodule.mem_top
        exact this
    · left
      have hMN : M ≤ N := fun v hv => by
        show Submodule.Quotient.mk v ∈ S.toSubmodule
        rw [(Submodule.Quotient.mk_eq_zero M).2 hv]
        exact Submodule.zero_mem _
      have hN := hmax N hNst hx hMN
      refine Subrepresentation.ext (eq_bot_iff.2 fun q hq => ?_)
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have : v ∈ N := hq
        rw [hN] at this
        exact (Submodule.mem_bot ℂ).2 ((Submodule.Quotient.mk_eq_zero M).2 this)
end PositivityTheory.Rg.DzCount
