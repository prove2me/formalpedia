-- Prove2me | Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixUnitDerivativeDiscreteSeriesMatrixCoeff
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixUnitDerivativeDiscreteSeriesMatrixCoeff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:49:44.970842+00:00
-- url     : https://prove2.me/theorems/de9ff4d8-18bd-5577-9818-6fc4164badf7
-- title:
--   Matrix Unit Derivative Discrete Series Matrix Coeff
-- statement:
--   Definitions and structural lemmas for Matrix Unit Derivative Discrete Series Matrix Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixUnitDerivativeDiscreteSeriesMatrixCoeff.lean

import Mathlib
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
noncomputable section
namespace GlobalTheory.CoeffEab
variable {p q n : ℕ}
end GlobalTheory.CoeffEab
end


