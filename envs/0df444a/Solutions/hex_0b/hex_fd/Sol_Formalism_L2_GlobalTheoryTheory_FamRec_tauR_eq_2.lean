-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.tauR_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:23:26.851794+00:00
-- url     : https://prove2.me/submissions/d46f20f7-19fe-4eed-ae12-96c271913408

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_15.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ramE_eq
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (z : slopeLatticeData.FinPl D.what₂.LL) :
    (famOf L m A).tauR z = (⌊DV.ur D (plB D z) (L.tau (plB D z))⌋ : ℝ) / (D.what₂.places.ramIdx (plB D z) : ℝ) := by
  show (tauZ L z : ℝ) / LChain2.ramE z = _
  rw [tauZ_apply, ramE_eq]
end Formalism.L2.GlobalTheoryTheory.FamRec
