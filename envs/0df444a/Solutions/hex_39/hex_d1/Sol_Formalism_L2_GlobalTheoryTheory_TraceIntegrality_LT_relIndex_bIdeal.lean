-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.relIndex_bIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:52.767242+00:00
-- url     : https://prove2.me/submissions/20a02d12-da84-41d5-8559-7c846c5e98a8

import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Theorems.hex_e4.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_diff_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (q : ℕ) (L : Submodule (𝓞 E) S.V) (hL : LatT S q L) (hq : q ≠ 0)
    (z : S.V) (hz : TrDual S L z) :
    (bIdeal S L z).toAddSubgroup.relIndex (differentIdeal ℤ (𝓞 E)).toAddSubgroup ≤ q ∧
    (bIdeal S L z).toAddSubgroup.relIndex (differentIdeal ℤ (𝓞 E)).toAddSubgroup ≠ 0 := by
  set g : 𝓞 E →+ S.V := (LinearMap.toSpanSingleton (𝓞 E) S.V z).toAddMonoidHom with hg
  have hc : (L.comap (LinearMap.toSpanSingleton (𝓞 E) S.V z)).toAddSubgroup = L.toAddSubgroup.comap g := by
    ext w; rfl
  have hb : (bIdeal S L z).toAddSubgroup =
      (L.comap (LinearMap.toSpanSingleton (𝓞 E) S.V z)).toAddSubgroup ⊓ (differentIdeal ℤ (𝓞 E)).toAddSubgroup := by
    ext w; rfl
  rw [hb, AddSubgroup.inf_relIndex_right, hc, AddSubgroup.relIndex_comap]
  have hle : (differentIdeal ℤ (𝓞 E)).toAddSubgroup.map g ≤ dualSub S L := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact diff_smul_mem S L z hz hδ
  have hq' : L.toAddSubgroup.relIndex (dualSub S L) ≠ 0 := by rw [hL.2]; exact hq
  refine ⟨hL.2 ▸ AddSubgroup.relIndex_le_of_le_right hle hq', fun h ↦ hq' ?_⟩
  exact AddSubgroup.relIndex_eq_zero_of_le_right hle h
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
