-- Prove2me | Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:21:36.386057+00:00
-- url     : https://prove2.me/theorems/30047c44-5395-5c05-bf60-d00f5b001b28
-- title:
--   Is Place Over Move Val Conj Pl
-- statement:
--   Definitions and structural lemmas for Is Place Over Move Val Conj Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPlaceOverMoveValConjPl.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open scoped Pointwise
namespace GlobalTheory.AntiLAdic
section Galois
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (cc : Ω ≃+* Ω)
  (hc : ∀ x : E, ∃ y : E, cc.symm (algebraMap E Ω x) = algebraMap E Ω y)
def conjHom : Formalism.ConjugateSelfDual.G E Ω →* Formalism.ConjugateSelfDual.G E Ω where
  toFun := conjAut cc hc
  map_one' := by
    ext x
    exact cc.apply_symm_apply x
  map_mul' g h := by
    ext x
    change cc (g (h (cc.symm x))) = cc (g (cc.symm (cc (h (cc.symm x)))))
    rw [RingEquiv.symm_apply_apply]
end Galois
section Places
variable {E : Type} [Field E] [NumberField E]
end Places
end GlobalTheory.AntiLAdic


