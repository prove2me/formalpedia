-- Prove2me | solution 1 for Formalism.L2.Col.pullW_tauOfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:28.662219+00:00
-- url     : https://prove2.me/submissions/7478643a-f5e9-4c46-80ff-9d51b2997348

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_08.hex_05.Thm_Formalism_L2_Col_seenC_not_bar
import Theorems.hex_98.hex_3b.Thm_Formalism_L2_Col_tauOfC_spec
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem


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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (h : seenC Pr u w)
    (P : {P // P ∈ Pr.vT u}) : pullW (tauOfC w P.1) w = P.1 :=
  (tauOfC_spec hX hPr u w (h.T_mem hX hPr) P).resolve_right (h.not_bar hPr _ P)
end Formalism.L2.Col
