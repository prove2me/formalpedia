-- Prove2me | solution 1 for GlobalTheory.GridParD.b_add_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:32.901311+00:00
-- url     : https://prove2.me/submissions/3a43ac01-26ec-47ed-b93e-eb10edd05199

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
variable (G : GridData)
namespace GlobalTheory.GridParD
theorem _root_.solution {h : ℚ} (hbb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → h < (G.b (l + 1) : ℚ) - G.b l) {l l' : ℕ} (h1 : 1 ≤ l)
    (hll : l < l') (hl' : l' ≤ G.m) : h + G.b l < G.b l' := by
  have e1 := hbb l h1 (by omega)
  have e2 : (G.b (l + 1) : ℚ) ≤ G.b l' := by
    rcases (Nat.succ_le_of_lt hll).eq_or_lt with h2 | h2
    · subst h2; exact le_rfl
    · exact_mod_cast (G.b_mono (l + 1) l' (by omega) h2 hl').le
  linarith
end GlobalTheory.GridParD
