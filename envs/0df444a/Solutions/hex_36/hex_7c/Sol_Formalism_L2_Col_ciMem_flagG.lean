-- Prove2me | solution 1 for Formalism.L2.Col.ciMem_flagG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:25.714725+00:00
-- url     : https://prove2.me/submissions/17bed2c5-73cd-402b-b47b-ace6e5f814e7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat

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
variable (P q)
namespace Formalism.L2.Col
theorem _root_.solution {k₀ n c s : ℕ} (v : Sp E (n + c)) :
    v ∈ LocE.flagG P q k₀ n c s ↔ ∀ l : Fin (n + c),
      IntAt P (((q : E) ^ (LocE.scE n (fun i => i + 1) l.1 + if s ≤ LocE.fPos k₀ c n l.1 then 1 else 0))⁻¹ * v l) := by
  unfold LocE.flagG
  exact ciMem_sclLat P q _ v
end Formalism.L2.Col
