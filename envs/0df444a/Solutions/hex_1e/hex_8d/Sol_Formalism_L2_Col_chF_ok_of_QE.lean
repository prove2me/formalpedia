-- Prove2me | solution 1 for Formalism.L2.Col.chF_ok_of_QE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:00:02.897568+00:00
-- url     : https://prove2.me/submissions/f46c9275-382a-45d6-8e45-bbde98eee410

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_85.hex_27.Def_Formalism_LocalToGlobal_Columns_TargetChF
import Theorems.hex_da.hex_4c.Thm_Formalism_L2_Col_frmGSD_ok_of_empty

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (u : Pr.Word) (j : ℕ) : (chF W sel mu L u j).Ok := by
  intro b
  exact frmGSD_ok_of_empty hX hQ _ (colVal_eqv W hX u j (Pr.vT u) Pr.vGs) (L.levG j b) (L.levQ j b)
end Formalism.L2.Col
