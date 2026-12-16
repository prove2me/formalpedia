-- Prove2me | solution 2 for GlobalTheory.RoadE.mem_one_iff_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:30:44.653925+00:00
-- url     : https://prove2.me/submissions/fd96b4b5-aebc-43c5-b53f-cf465bb51a39

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_35.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOneIffIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CMVal
open GlobalTheory GlobalTheory.RoadE
variable {E : Type} [Field E] [NumberField E]
theorem _root_.solution (a : maximalRealSubfield E) :
    a ∈ (1 : Submodule (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ↔ IsIntegral ℤ (a : E) := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact (RingOfIntegers.isIntegral_coe y).map ((maximalRealSubfield E).subtype.toIntAlgHom)
  · intro h
    have h' : IsIntegral ℤ a :=
      (isIntegral_algHom_iff ((maximalRealSubfield E).subtype.toIntAlgHom) Subtype.val_injective).1 h
    exact ⟨⟨a, h'⟩, rfl⟩
