-- Prove2me | solution 1 for Formalism.L2.Col.clS_bd_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:44:11.07382+00:00
-- url     : https://prove2.me/submissions/5731a82d-6455-4bd1-8469-c8a975800f28

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg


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
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {m : ℕ} {x : E} (hx : IntAt P ((q : E) ^ m * x)) : IntAt P ((q : E) ^ m * -x) := by
  rw [mul_neg]
  exact ciIntAt_neg hx
end Formalism.L2.Col
