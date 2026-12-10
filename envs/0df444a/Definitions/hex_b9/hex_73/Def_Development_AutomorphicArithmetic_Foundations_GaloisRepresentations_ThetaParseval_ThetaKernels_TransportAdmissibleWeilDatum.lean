-- Prove2me | Definitions.hex_b9.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TransportAdmissibleWeilDatum
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TransportAdmissibleWeilDatum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T01:05:16.050948+00:00
-- url     : https://prove2.me/theorems/b973dd1f-5b5a-57ff-b183-5c1cad1e5fc9
-- title:
--   Transport Admissible Weil Datum
-- statement:
--   Definitions and structural lemmas for Transport Admissible Weil Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/TransportAdmissibleWeilDatum.lean

import Definitions.hex_5f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmPreservesAdmissibleForms
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_5c.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_WeilRepresentationPairContinuous
import Definitions.hex_4c.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_WeilPairLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open scoped TensorProduct Matrix ENNReal Classical
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.WeilAdmCM
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.WeilAdmCM
namespace GlobalTheory.WeilAdmCM
end GlobalTheory.WeilAdmCM
end
end


