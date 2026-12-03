-- Prove2me | solution 1 for Formalism.L2.Col.hiConj_of_conjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:48.562586+00:00
-- url     : https://prove2.me/submissions/2be5042f-6f66-4dfc-93db-cce195992bfe

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm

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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P = P) : HiConj P.asIdeal := by
  intro a ha
  have h' : a ∈ (conjPrime₂ P).asIdeal := by rw [hP]; exact ha
  exact Ideal.mem_comap.1 h'
end Formalism.L2.Col
