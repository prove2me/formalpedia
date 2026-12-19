-- Prove2me | Definitions.hex_d6.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutQ0
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutQ0
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:35:21.905198+00:00
-- url     : https://prove2.me/theorems/d657f2f7-12de-5d66-b704-1902ff121cb0
-- title:
--   Aut Q0
-- statement:
--   Definitions and structural lemmas for Aut Q0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/AutQ0.lean

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
import Definitions.hex_c8.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AAcrossOf
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_97.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_WeakOfAtt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep UpperTheory.V.Af
namespace UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
section Conv
variable {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}
end Conv
end UpperTheory.GalN.V
end
end


