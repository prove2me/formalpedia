-- Prove2me | solution 1 for Formalism.L2.Col.arithmetic_index_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:17:37.438452+00:00
-- url     : https://prove2.me/submissions/984bb935-7533-48ce-b783-5120e3f4b0bd

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis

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
theorem _root_.solution {a c e i : ℕ} (hi : i < c) : a + (c - (i + 1)) * e + e ≤ a + c * e := by
  have h1 : (c - (i + 1)) * e + e = (c - i) * e := by
    rw [show c - i = (c - (i + 1)) + 1 by omega, Nat.succ_mul]
  have h2 : (c - i) * e ≤ c * e := Nat.mul_le_mul_right e (by omega)
  omega
end Formalism.L2.Col
