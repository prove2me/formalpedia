-- Prove2me | Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:05.507328+00:00
-- url     : https://prove2.me/theorems/7417ab57-6553-5f9b-928c-624b31a2526b
-- title:
--   Exists Local Hecke Matrix Intermediate Lattice
-- statement:
--   Definitions and structural lemmas for Exists Local Hecke Matrix Intermediate Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalHeckeMatrixIntermediateLattice.lean

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
namespace GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct
def intMat {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (Z : GL (Fin n) (v.adicCompletion F)) (hZ : ∀ i j, Z.1 i j ∈ Formalism.UG.Ov F v) :
    Matrix (Fin n) (Fin n) (Formalism.UG.Ov F v) :=
  Matrix.of fun i j => ⟨Z.1 i j, hZ i j⟩
end GlobalTheory.HeckeLocMatrix


