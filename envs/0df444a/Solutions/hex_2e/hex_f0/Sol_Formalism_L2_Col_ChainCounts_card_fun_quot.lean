-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.card_fun_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:57.250243+00:00
-- url     : https://prove2.me/submissions/403949ae-e557-431c-aaec-4b8b8575dd90

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot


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
theorem _root_.solution {n : ℕ} (P : HeightOneSpectrum (𝓞 X.E)) :
    Nat.card (Fin n → Fin n → 𝓞 X.E ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal ^ (n * n) := by
  rw [Nat.card_fun, Nat.card_fun, card_quot, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
end Formalism.L2.Col.ChainCounts
