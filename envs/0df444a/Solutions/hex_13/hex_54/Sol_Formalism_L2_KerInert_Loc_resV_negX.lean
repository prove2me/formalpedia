-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_negX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:44:36.788827+00:00
-- url     : https://prove2.me/submissions/ef51828d-eb2d-41db-9c39-552e2c663faa

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_49.hex_cb.Thm_Formalism_L2_KerInert_Loc_resV_neg
import Theorems.hex_bf.hex_7d.Thm_Formalism_L2_KerInert_Loc_resV_X
import Theorems.hex_d5.hex_c2.Thm_Formalism_L2_KerInert_Loc_resV_X_off
import Theorems.hex_c4.hex_46.Thm_Formalism_L2_KerInert_Loc_resV_subst_diag
import Theorems.hex_27.hex_4d.Thm_Formalism_L2_KerInert_Loc_hasSubst_negX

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
variable {ι κ R : Type} [CommRing R]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f) (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.subst (fun i => -(MvPowerSeries.X i : MvPowerSeries ι R)) g) =
      MvPowerSeries.subst (fun k => -(MvPowerSeries.X k : MvPowerSeries κ R)) (resV f g) := by
  refine resV_subst_diag hf hasSubst_negX hasSubst_negX (fun k => ?_) (fun i hi => ?_) g
  · rw [resV_neg, resV_X hf]
  · rw [resV_neg, resV_X_off hf i hi, neg_zero]
end Formalism.L2.KerInert.Loc
