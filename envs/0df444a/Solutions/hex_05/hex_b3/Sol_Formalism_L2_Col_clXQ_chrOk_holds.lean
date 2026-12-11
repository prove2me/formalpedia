-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_chrOk_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:56.924304+00:00
-- url     : https://prove2.me/submissions/e8a081b9-6129-4495-939f-4f3bd4a28021

import Definitions.hex_09.hex_36.Def_Formalism_LocalToGlobal_Columns_ClXQSrcEvHolds
import Definitions.hex_2e.hex_35.Def_Formalism_LocalToGlobal_Columns_CqCard
import Definitions.hex_a4.hex_87.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQF
import Theorems.hex_d8.hex_32.Thm_Formalism_L2_Col_clXQ_chrOk_of
import Theorems.hex_23.hex_3b.Thm_Formalism_L2_Col_cq_covT
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (hc : cst.Ok) {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hd : TwDegOne X w.1) (hi : i + 2 ≤ R.m)
    (hD : i + 1 ≤ cst.D w) {hal : AutY X R i} {h : AutY X R (i + 1)} (hba : TwBdd (Pr := Pr) i w.1 hal)
    (hbb : TwBdd (Pr := Pr) (i + 1) w.1 h) (hint : prCat (Pr := Pr) cst.sharp (i + 1) w.1 h ≤ GLint X.E (R.N (i + 1)) w.1)
    (hne : FiniteSumNonzeroLargeDepth Ch sel mu cst i w hal h) : TwChrOk Ch sel mu cst (i + 1) w h :=
  clXQ_chrOk_of cq_covT hc hw hd hi hD hba hbb hint hne
end Formalism.L2.Col
