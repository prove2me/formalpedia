-- Prove2me | Definitions.hex_3a.hex_45.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_DegreeLeOfCoeffProdNe
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_DegreeLeOfCoeffProdNe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:29:39.430233+00:00
-- url     : https://prove2.me/theorems/3a4563a6-724f-5ed2-ab83-585d7db9a4b5
-- title:
--   Degree Le Of Coeff Prod Ne
-- statement:
--   Definitions and structural lemmas for Degree Le Of Coeff Prod Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/DegreeLeOfCoeffProdNe.lean

import Definitions.hex_19.hex_61.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgGr
import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_d6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_JetsInOfOneVariable
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e3.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_FrobeniusExtensionOnInclusion
import Theorems.hex_7c.hex_a2.Thm_Formalism_FG_FormalGroupCoefficients_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
namespace GrP
open MvPowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]
end GrP
end Formalism.L2.KerInert
namespace Formalism.L2.KerInert
namespace GrP
open MvPowerSeries Formalism.InvariantFactorPaths.G7
variable {K : Type} [NormedField K] [IsUltrametricDist K]
end GrP
end Formalism.L2.KerInert
namespace Formalism.L2.KerInert
namespace GrP
open MvPowerSeries Formalism.InvariantFactorPaths.G7
variable {K : Type} [NormedField K] [IsUltrametricDist K]
section Tri
variable {n : Type} [Fintype n] [DecidableEq n]
end Tri
end GrP
end Formalism.L2.KerInert
namespace Formalism.L2.KerInert
namespace GrP
open MvPowerSeries Formalism.InvariantFactorPaths.G7
section Lin
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def lin {m n : Type} [Fintype n] (M : Matrix m n K) (i : m) : MvPowerSeries n K := ∑ j, C (M i j) * X j
end Lin
section Undo
variable (l : ℕ) [Fact l.Prime]
def qF : PowerSeries ℂ_[l] := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (lgF ℂ_[l] l)
end Undo
end GrP
end Formalism.L2.KerInert
namespace Formalism.L2.KerInert
namespace GrP
open MvPowerSeries Formalism.InvariantFactorPaths.G7
end GrP
end Formalism.L2.KerInert
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv)
namespace AlgGrP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end AlgGrP
end Formalism.L2.KerInert


