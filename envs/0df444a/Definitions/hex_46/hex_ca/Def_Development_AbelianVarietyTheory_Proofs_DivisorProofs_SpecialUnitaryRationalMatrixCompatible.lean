-- Prove2me | Definitions.hex_46.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRationalMatrixCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRationalMatrixCompatible
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T20:47:45.172873+00:00
-- url     : https://prove2.me/theorems/46ca194d-f419-51fc-8bff-134f2761f114
-- title:
--   Special Unitary Rational Matrix Compatible
-- statement:
--   Definitions and structural lemmas for Special Unitary Rational Matrix Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryRationalMatrixCompatible.lean

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_0f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroupStatement
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end General
end GlobalTheory.MassLink.StabLink
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
example (D : D7) (x : D.host.E) : letI : IsCMField D.host.E := D.host.isCMField_hostE;
    D.sp.cm.sig x = IsCMField.complexConj D.host.E x := rfl
end GlobalTheory.MassLink.StabLink
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
section Herm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Herm
end GlobalTheory.MassLink.StabLink
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
end GlobalTheory.MassLink.StabLink
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
end GlobalTheory.MassLink.StabLink
namespace GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
end GlobalTheory.MassLink.StabLink


