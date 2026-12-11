-- Prove2me | solution 1 for Formalism.L2.Col.twTop_chF_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:00:10.817501+00:00
-- url     : https://prove2.me/submissions/a01c42c0-db62-4413-924a-d0b4120d7b7f

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Theorems.hex_9a.hex_0e.Thm_Formalism_L2_Col_twTt_open
import Theorems.hex_cb.hex_47.Thm_Formalism_L2_Col_chF_ok_twIdxTop
import Theorems.hex_18.hex_b8.Thm_TwChrOne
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (W : Wts X Pr.Word R) (hX : X.Ok) {cst : LocCst X (rowSG Pr sel mu)} (hc : cst.Ok)
    (hQg : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (m2 : ℕ) (u : Pr.Word) (j : ℕ) :
    (chF W sel mu (twIdxTop Ch sel mu cst m2 (twLt Ch) (twTt sel mu)) u j).Ok :=
  chF_ok_twIdxTop W Ch sel mu cst m2 (twLt Ch) (twTt sel mu) hX hc hQg (fun j' _ => twTt_open (R := R) sel mu j') u j
end Formalism.L2.Col
