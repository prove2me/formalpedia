-- Prove2me | Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:04:25.234922+00:00
-- url     : https://prove2.me/theorems/3774160b-d5e0-53b3-9ef9-4f1c170d2610
-- title:
--   Level Fock Vector Heisenberg Average Isotropic Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Level Fock Vector Heisenberg Average Isotropic Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement.lean

import Mathlib
import Definitions.hex_5a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZero
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow


