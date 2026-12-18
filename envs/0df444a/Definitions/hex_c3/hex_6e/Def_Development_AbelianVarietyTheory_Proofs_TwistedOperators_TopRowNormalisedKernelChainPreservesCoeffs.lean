-- Prove2me | Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffs
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:36:57.057745+00:00
-- url     : https://prove2.me/theorems/c36e6fc6-99f7-5c13-b067-17f670974f15
-- title:
--   Top Row Normalised Kernel Chain Preserves Coeffs
-- statement:
--   Definitions and structural lemmas for Top Row Normalised Kernel Chain Preserves Coeffs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopRowNormalisedKernelChainPreservesCoeffs.lean

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_3d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDecoratedLatticeForms
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RowTest.ColField
open MvPolynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coeff
variable {ι : Type} [Fintype ι] {n : ℕ}
end Coeff
end GlobalTheory.RowTest.ColField
namespace GlobalTheory.RowTest.ColField
open MvPolynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.RowTest.ColField


