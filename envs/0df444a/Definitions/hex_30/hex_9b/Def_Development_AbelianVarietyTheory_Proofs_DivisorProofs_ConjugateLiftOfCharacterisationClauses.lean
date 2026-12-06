-- Prove2me | Definitions.hex_30.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftOfCharacterisationClauses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftOfCharacterisationClauses
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:51:23.428718+00:00
-- url     : https://prove2.me/theorems/309b9721-4341-5029-866e-3ef5826e562a
-- title:
--   Conjugate Lift Of Characterisation Clauses
-- statement:
--   Definitions and structural lemmas for Conjugate Lift Of Characterisation Clauses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLiftOfCharacterisationClauses.lean

import Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfCore
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefAtOfPosDef
import Definitions.hex_99.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChange
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_6f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPForms
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoefModel
end GlobalTheory.CoefModel
namespace GlobalTheory.ConjForms
end GlobalTheory.ConjForms
namespace GlobalTheory.GalLift
end GlobalTheory.GalLift
namespace GlobalTheory.GalLift.Vec
end GlobalTheory.GalLift.Vec
namespace GlobalTheory.ConjThetaIntegral
open scoped Topology ComplexOrder
end GlobalTheory.ConjThetaIntegral
namespace GlobalTheory.GalLift.ProjLift
end GlobalTheory.GalLift.ProjLift
namespace GlobalTheory.GalLift
end GlobalTheory.GalLift
end


