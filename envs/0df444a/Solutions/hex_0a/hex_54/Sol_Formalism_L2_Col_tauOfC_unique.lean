-- Prove2me | solution 1 for Formalism.L2.Col.tauOfC_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:28.073609+00:00
-- url     : https://prove2.me/submissions/714cbf39-3023-418d-8763-5c5e09438af6

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f9.hex_9b.Thm_Formalism_L2_Col_existsUnique_sees
import Theorems.hex_98.hex_3b.Thm_Formalism_L2_Col_tauOfC_spec
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable [Nonempty X.Tau]
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) (P : {P // P ∈ Pr.vT u}) {τ : X.Tau} (h : SeesP w τ P.1 ∨ SeesPbar w τ P.1) :
    tauOfC w P.1 = τ :=
  (existsUnique_sees hX hPr u w hw P).unique (tauOfC_spec hX hPr u w hw P) h
end Formalism.L2.Col
