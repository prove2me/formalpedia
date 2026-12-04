-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.simeq_resV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:16:46.713855+00:00
-- url     : https://prove2.me/submissions/67e627b6-f999-4019-ac09-8c2e3c22ff07

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_15.hex_48.Thm_Formalism_L2_KerInert_Loc_resV_one
import Theorems.hex_c6.hex_7b.Thm_Formalism_L2_KerInert_Loc_resV_add
import Theorems.hex_70.hex_f5.Thm_Formalism_L2_KerInert_Loc_resV_sub
import Theorems.hex_4a.hex_b7.Thm_Formalism_L2_KerInert_Loc_cc_resV
import Theorems.hex_3f.hex_3f.Thm_Formalism_L2_KerInert_Loc_resV_map
import Theorems.hex_d4.hex_61.Thm_Formalism_L2_KerInert_Loc_resV_inParam
import Theorems.hex_8d.hex_16.Thm_Formalism_L2_KerInert_Loc_resV_expS
import Theorems.hex_84.hex_3a.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_resV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution {ι κ : Type} [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    {a b : MvPowerSeries ι (K0 p)} (h : Simeq p a b) : Simeq p (resV f a) (resV f b) := by
  rw [Simeq] at h ⊢
  obtain ⟨h0, c, hc0, hc⟩ := h
  refine ⟨by rw [← resV_sub, cc_resV, h0], resV f c, by rw [cc_resV, hc0], ?_⟩
  rw [← resV_sub, ← resV_inParam hf, ← resV_expS hf, hc, resV_add, resV_one hf, resV_map]
end Formalism.L2.KerInert.Loc
