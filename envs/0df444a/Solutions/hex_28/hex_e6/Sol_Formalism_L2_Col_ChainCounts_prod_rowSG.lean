-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.prod_rowSG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:37:15.484158+00:00
-- url     : https://prove2.me/submissions/911a1d66-8445-4a2f-a30a-4a5bcb37a974

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_e0.hex_85.Thm_Formalism_L2_Col_ChainCounts_rowSG_eq_of_QE
import Theorems.hex_1b.hex_4c.Thm_Formalism_L2_Col_ChainCounts_prod_vGs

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
theorem _root_.solution (hPr : Pr.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (D : ℕ) :
    ∏ P : rowSG Pr sel mu, Ideal.absNorm P.1.asIdeal ^ D = (Pr.g 0 * Pr.g 1) ^ (X.f * D) := by
  rw [Finset.prod_coe_sort (rowSG Pr sel mu) (fun P => Ideal.absNorm P.asIdeal ^ D), rowSG_eq_of_QE sel mu hQ, Finset.prod_pow,
    prod_vGs hPr, ← pow_mul]
end Formalism.L2.Col.ChainCounts
