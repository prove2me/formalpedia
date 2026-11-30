-- Prove2me | solution 1 for GlobalTheory.HatNF.StartForm.comm_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:15.884518+00:00
-- url     : https://prove2.me/submissions/70aced56-4947-41fb-9fed-b26df7b040c8

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_ef.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWord
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.StartForm
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace GlobalTheory.HatNF.StartForm
theorem _root_.solution (L : LevelData A r) {x y : A} (hx : x ∈ Submonoid.closure L.fns)
    (hy : y ∈ Submonoid.closure L.fns) : Commute x y := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact L.fns_comm x hx y hy
    | one => exact Commute.one_right _
    | mul a b _ _ ha hb => exact ha.mul_right hb
  | one => exact Commute.one_left _
  | mul a b _ _ ha hb => exact ha.mul_left hb
end GlobalTheory.HatNF.StartForm
