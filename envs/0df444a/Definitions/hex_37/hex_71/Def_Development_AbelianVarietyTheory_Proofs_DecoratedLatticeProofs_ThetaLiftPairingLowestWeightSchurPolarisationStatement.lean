-- Prove2me | Definitions.hex_37.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftPairingLowestWeightSchurPolarisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftPairingLowestWeightSchurPolarisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:11.91172+00:00
-- url     : https://prove2.me/theorems/377148e6-8d7e-5462-8810-741c7aa8c867
-- title:
--   Theta Lift Pairing Lowest Weight Schur Polarisation Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Pairing Lowest Weight Schur Polarisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftPairingLowestWeightSchurPolarisationStatement.lean

import Mathlib
import Definitions.hex_02.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftPairingLowestWeightSchurPolarisation
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockCoefficientExtremalEqDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues


