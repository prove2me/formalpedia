-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FitTw.val_sq_nonsplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:50:18.075395+00:00
-- url     : https://prove2.me/submissions/e7987577-52ef-402c-8d22-ba8d792766cf

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fe.hex_fd.Thm_GlobalTheory_TypeValues_val_sq_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeightCounting.FitTw
theorem _root_.solution (D : D7) {χ : HChar D.host.E} (ht : χ.TrivOn D.host.F) {v : PlE D.host} (hu : χ.UnrAt v)
    (hv : ¬ IsSplitPl D.host v) : χ.val v ^ 2 = 1 := by
  refine TypeValues.val_sq_eq_one D.sp.cm ht hu ?_
  have h : ∀ x ∈ v.asIdeal, Formalism.L2.Col.cO D.host.E x ∈ v.asIdeal := fun x hx => by
    by_contra hn
    refine hv ⟨x, hx, fun y hy hm => hn ?_⟩
    have : Formalism.L2.Col.cO D.host.E x = y := RingOfIntegers.ext ((Formalism.BasicNotions.bridge_star_holds D.R D.host (x : D.host.E)).trans hy.symm)
    rwa [this]
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  rw [Formalism.L2.Col.mem_conjP]
  refine ⟨fun h1 => ?_, h a⟩
  have := h _ h1
  rwa [Formalism.L2.Col.cO_cO] at this
end GlobalTheory.HeightCounting.FitTw
