-- Prove2me | Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:32.973632+00:00
-- url     : https://prove2.me/theorems/4811eb5e-a9cd-5798-be03-c0a1dfbd783d
-- title:
--   Colimit
-- statement:
--   Definitions and structural lemmas for Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
section Level
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
abbrev localLevelRep :
    Rep ℤ (MulAction.stabilizer Gal(F.1/K.1) (placeOfEmbedding ι F).1.asIdeal) :=
  Rep.ofMulDistribMulAction (MulAction.stabilizer Gal(F.1/K.1) (placeOfEmbedding ι F).1.asIdeal)
    ((placeOfEmbedding ι F).1.adicCompletion F.1)ˣ
abbrev localCochainsInfl :
    cochainsComplex (localLevelRep ι F) ⟶
      cochainsComplex (galUnitsZ (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1))) :=
  cochainsMapAlong (localDecompHom ι F) (continuous_localDecompHom ι F) (localUnitsMor ι F)
end Level
section Transition
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
end Transition
section Generic
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
end Generic
section GenericTransition
variable {F M E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ M)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [Fact (M ≤ E)] [F.1.fixingSubgroup.Normal] [M.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
end GenericTransition
end
end GroundTheory.ProfCoh


