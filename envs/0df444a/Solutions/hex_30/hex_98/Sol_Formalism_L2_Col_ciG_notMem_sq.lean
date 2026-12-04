-- Prove2me | solution 1 for Formalism.L2.Col.ciG_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:57.815317+00:00
-- url     : https://prove2.me/submissions/d5088457-2d34-430b-bbf5-b5e08be43580

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_25.hex_48.Thm_Formalism_L2_Col_ciConjPiG_notMem_sq
import Theorems.hex_fe.hex_c9.Thm_Formalism_L2_Col_ciPiG_notMem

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
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) :
    ((Pr.g i : ℕ) : 𝓞 X.E) ∉ w.asIdeal ^ 2 := by
  intro h
  rw [← hPr.piG_norm i] at h
  have := w.isPrime
  rcases Ideal.IsPrime.mul_mem_pow w.asIdeal h with h1 | h1
  · exact ciPiG_notMem hPr i hw h1
  · exact ciConjPiG_notMem_sq hX hPr i hw h1
end Formalism.L2.Col
