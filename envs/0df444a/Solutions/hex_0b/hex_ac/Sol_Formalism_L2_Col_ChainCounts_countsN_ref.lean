-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.countsN_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:17:36.124478+00:00
-- url     : https://prove2.me/submissions/80981483-d4dd-4af6-91a4-e4a2dde15511

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_e5.hex_f8.Thm_Formalism_L2_Col_ChainCounts_countsN_of
import Theorems.hex_90.hex_a9.Thm_Formalism_L2_Col_ChainCounts_unifG_of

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
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {Ch : Chars X Pr R.m}
    {G : ChGlob X R.m} {m2 : ℕ} (hL : ChIdx.Ok Ch sel mu cst L G m2) : CountsN sel mu cst L m2 :=
  countsN_of sel mu cst L hL hPr (unifG_of hX hPr) hQ
end Formalism.L2.Col.ChainCounts
