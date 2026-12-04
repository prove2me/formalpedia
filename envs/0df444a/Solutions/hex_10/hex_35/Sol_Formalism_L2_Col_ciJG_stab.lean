-- Prove2me | solution 1 for Formalism.L2.Col.ciJG_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:29.477562+00:00
-- url     : https://prove2.me/submissions/eff8cc13-fb20-4e21-9a35-64787ee8fcac

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ r0 t n c : ℕ} {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hr : r ∈ LocE.JG P q k₀ r0 t n c) {s : ℕ}
    (hs : s < r0 ∨ ∃ i, s = r0 + i * t) : r ∈ stabL E (n + c) (LocE.flagG P q k₀ n c s) := by
  have h2 := hr.2
  rcases hs with hs | hs
  · exact (h2.2 s hs).1
  · exact h2.1 s hs
end Formalism.L2.Col
