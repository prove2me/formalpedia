-- Prove2me | solution 1 for Formalism.L2.KerInert.admissible_eleventh_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:39:32.189248+00:00
-- url     : https://prove2.me/submissions/bf40c87f-acf5-4ee0-bf83-30cf5ddbb23d

import Definitions.hex_90.hex_a0.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalA
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_e5.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ExistsWittSeriesInverseFormalGroupIso
import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Theorems.hex_b3.hex_29.Thm_Formalism_L2_KerInert_inert_facts_first_hold
import Theorems.hex_59.hex_86.Thm_Formalism_L2_KerInert_admissible_eleventh_of_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend
namespace Formalism.L2.KerInert
theorem _root_.solution (D : Formalism.BasicNotions.D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ) (p : ℕ)
    [Fact p.Prime] (g : G1 p) (hLT : LTIso g) (hAt : At D cc δ g) (h5 : 5 ≤ p) (hin : InertK D p)
    (hW : ModelOverW g.lam g.abelian₂ g.C) (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (Y : Formalism.MainNotions.FormalGroupSystem.Pend X) (hY : Y.be = beLT hLT) :
    Formalism.MainNotions.FormalGroupSystem.adm11 D X Y :=
  admissible_eleventh_of_facts inert_facts_first_hold D cc δ p g hLT hAt h5 hin hW X Y hY
end Formalism.L2.KerInert
