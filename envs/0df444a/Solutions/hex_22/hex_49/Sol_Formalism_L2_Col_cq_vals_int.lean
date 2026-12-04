-- Prove2me | solution 1 for Formalism.L2.Col.cq_vals_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:47:50.554393+00:00
-- url     : https://prove2.me/submissions/cf701fb9-190c-4d08-93c5-ff129814ae35

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_bb.hex_4a.Thm_Formalism_L2_Col_ocbS_intAt_natCast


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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {A B : ℕ} {v : E} (hv : v ∈ LocE.valsQ E q A B) (hq0 : (q : E) ≠ 0) : IntAt P ((q : E) ^ A * v) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hq0)]
  exact ocbS_intAt_natCast i
end Formalism.L2.Col
