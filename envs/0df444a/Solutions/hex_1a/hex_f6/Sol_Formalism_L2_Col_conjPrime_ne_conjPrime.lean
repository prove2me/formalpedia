-- Prove2me | solution 1 for Formalism.L2.Col.conjPrime_ne_conjPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:32.739404+00:00
-- url     : https://prove2.me/submissions/005ef781-5739-49a2-898d-a6d373441a5e

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (h : Q ≠ P) : conjPrime₂ Q ≠ conjPrime₂ P := fun e =>
  h (by rw [← conjugatePrime_conjugatePrime Q, e, conjugatePrime_conjugatePrime])
end Formalism.L2.Col
