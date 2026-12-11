-- Prove2me | Definitions.hex_bd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibility
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibility
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:06:06.012263+00:00
-- url     : https://prove2.me/theorems/bd09ea63-8cfa-5c93-a124-d5eb03c8d3bf
-- title:
--   Lift Tests Modular Lattice Of Core Compatibility
-- statement:
--   Definitions and structural lemmas for Lift Tests Modular Lattice Of Core Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftTestsModularLatticeOfCoreCompatibility.lean

import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_80.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeChoiceClausesOfWeakCharacterisationAtFaceAl
import Definitions.hex_dc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftsOfRationalFormsRationalOfClausesStatement
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTestBOfRatG
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLat3OfTie
import Definitions.hex_10.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsRationalIffRecord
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
noncomputable section
namespace GlobalTheory.PrimIn
end GlobalTheory.PrimIn
end


