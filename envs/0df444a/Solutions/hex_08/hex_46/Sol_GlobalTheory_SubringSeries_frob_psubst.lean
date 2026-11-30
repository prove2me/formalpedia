-- Prove2me | solution 1 for GlobalTheory.SubringSeries.frob_psubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:10.911219+00:00
-- url     : https://prove2.me/submissions/81cc8171-5748-4eaf-a1c5-cb6841b3c417

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_SubringSeries_frob_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {a : MvPowerSeries κ K} (ha : constantCoeff a = 0) (f : PowerSeries K) :
    frob p hp σ κ (f.subst a) = (PowerSeries.map σ f).subst (frob p hp σ κ a) :=
  frob_subst (ι := Unit) (a := fun _ => a) (fun _ => ha) f
end GlobalTheory.SubringSeries
