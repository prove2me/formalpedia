-- Prove2me | Definitions.hex_74.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianJetsAtOriginEqFockVectors
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianJetsAtOriginEqFockVectors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:10:42.123464+00:00
-- url     : https://prove2.me/theorems/74ab1c54-525b-5edb-a06a-a64da6094cf0
-- title:
--   Fock Gaussian Jets At Origin Eq Fock Vectors
-- statement:
--   Definitions and structural lemmas for Fock Gaussian Jets At Origin Eq Fock Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianJetsAtOriginEqFockVectors.lean

import Mathlib
import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_fb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FoldrHolDEqIteratedFDeriv
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianReadingDifferentiableStatement
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorMultiplierAntilinearStatement
import Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorReadingStatement
import Definitions.hex_50.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOZeroEqJetP
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
namespace GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}
end GlobalTheory.FockTransl.Jet
end


