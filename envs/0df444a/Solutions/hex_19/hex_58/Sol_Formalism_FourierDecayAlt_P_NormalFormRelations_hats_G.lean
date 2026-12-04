-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.hats_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:09.348191+00:00
-- url     : https://prove2.me/submissions/151f8bfa-1e5e-48ab-8f7a-d827fc454fdc

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_c8.hex_35.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_hat_G
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (h : List A) (hh : ∀ a ∈ h, a ∈ hats L) :
    ∃ h' : List A, h'.length = h.length ∧ (∀ a ∈ h', a ∈ hats L) ∧ h.prod * L.G = L.G * h'.prod := by
  induction h with
  | nil => exact ⟨[], rfl, hh, by simp⟩
  | cons X h ih =>
    obtain ⟨h', hl, hh', e⟩ := ih fun a ha => hh a (List.mem_cons_of_mem _ ha)
    obtain ⟨X', hX', e'⟩ := hat_G L X (hh X List.mem_cons_self)
    refine ⟨X' :: h', by simp [hl], fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hX'
      · exact hh' a ha
    · rw [List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]
end Formalism.FourierDecayAlt.P.NormalFormRelations
