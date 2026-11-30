-- Prove2me | Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:01.747732+00:00
-- url     : https://prove2.me/theorems/3ce8839a-20a4-52b7-8d32-cc67181080f1
-- title:
--   Rec Cyclic
-- statement:
--   Definitions and structural lemmas for Rec Cyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclic.lean

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
def RecCyc.kerChar (χ : charGrp (GK p K)) : Subgroup (GK p K) where
  carrier := {g | χ.1 (Additive.ofMul g) = 0}
  one_mem' := map_zero χ.1
  mul_mem' := fun {a b} ha hb => by
    show χ.1 (Additive.ofMul a + Additive.ofMul b) = 0
    rw [map_add, show χ.1 (Additive.ofMul a) = 0 from ha, show χ.1 (Additive.ofMul b) = 0 from hb, add_zero]
  inv_mem' := fun {a} ha => by
    show χ.1 (- Additive.ofMul a) = 0
    rw [map_neg, show χ.1 (Additive.ofMul a) = 0 from ha, neg_zero]
noncomputable def RecCyc.charBar [(subG p K L).Normal] (χ : charGrp (GK p K)) (hχ : TrivOn p K L χ) :
    Additive (GalLK p K L) →+ QZ :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (subG p K L) (AddMonoidHom.toMultiplicativeRight χ.1)
    (fun g hg => congrArg Multiplicative.ofAdd (hχ g hg)))
end ReciprocityTheory.DiscreteGroups.LocalClassField


