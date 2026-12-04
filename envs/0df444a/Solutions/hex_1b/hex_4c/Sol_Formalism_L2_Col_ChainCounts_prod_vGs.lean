-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.prod_vGs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:32:24.526223+00:00
-- url     : https://prove2.me/submissions/90794eb9-add9-4dcb-9c57-4bd033e370ea

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts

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
theorem _root_.solution (hPr : Pr.Ok) : ∏ P ∈ Pr.vGs, Ideal.absNorm P.asIdeal = (Pr.g 0 * Pr.g 1) ^ X.f := by
  unfold Primes.vGs
  rw [Finset.prod_union]
  · rw [Finset.prod_congr rfl (fun P hP => hPr.vG_norm 0 P hP), Finset.prod_congr rfl (fun P hP => hPr.vG_norm 1 P hP),
      Finset.prod_const, Finset.prod_const, hPr.vG_card 0, hPr.vG_card 1, mul_pow]
  · rw [Finset.disjoint_left]
    intro P h0 h1
    exact hPr.g_ne ((hPr.vG_norm 0 P h0).symm.trans (hPr.vG_norm 1 P h1))
end Formalism.L2.Col.ChainCounts
