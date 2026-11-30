-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.qdet_commute_dualE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:10.11533+00:00
-- url     : https://prove2.me/submissions/1bb02b85-56de-42a1-a4b4-6ebfc1dee15b

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_90.hex_8a.Thm_GlobalTheory_AlgInfChar_glRel_dualE
import Theorems.hex_cc.hex_e5.Thm_GlobalTheory_AlgInfChar_dualE_comm
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace GlobalTheory.AlgInfChar
theorem _root_.solution (Ξ : AlgRep E a) (τ τ' : E →+* ℂ) (u : ℂ) (i j : Fin a) :
    Commute (Formalism.REAL.qdet (dualE Ξ τ) u) (dualE Ξ τ' i j) := by
  by_cases h : τ = τ'
  · subst h; exact Formalism.REAL.qDetCentral _ a _ (glRel_dualE Ξ τ) u i j
  · refine Commute.sum_left _ _ _ fun σ _ => Commute.mul_left (Int.cast_commute _ _)
      (Commute.list_prod_left _ _ fun x hx => ?_)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    refine Commute.add_left ?_ (dualE_comm Ξ h _ _ _ _)
    split_ifs
    · exact Algebra.commutes _ _
    · exact Commute.zero_left _
end GlobalTheory.AlgInfChar
