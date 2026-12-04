-- Prove2me | Definitions.hex_2b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormSemiLocalWhittakerSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormSemiLocalWhittakerSpace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:42:13.725122+00:00
-- url     : https://prove2.me/theorems/2b50b1d1-b467-5e0e-bd0e-f5392929d28d
-- title:
--   Exists Cusp Form Semi Local Whittaker Space
-- statement:
--   Definitions and structural lemmas for Exists Cusp Form Semi Local Whittaker Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormSemiLocalWhittakerSpace.lean

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompactStatement
import Definitions.hex_99.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalWhittakerCoefficientLinearArchimedeanKerneStatement
import Definitions.hex_41.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory Topology
namespace GlobalTheory.JSW.MirSemi
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.JSW.MirSemi


