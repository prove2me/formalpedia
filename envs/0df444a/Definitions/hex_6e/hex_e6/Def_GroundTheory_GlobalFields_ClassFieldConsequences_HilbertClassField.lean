-- Prove2me | Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- name    : GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:28.420107+00:00
-- url     : https://prove2.me/theorems/6ee64694-54c2-5f1c-a546-2591899b4f1e
-- title:
--   Hilbert Class Field
-- statement:
--   Definitions and structural lemmas for Hilbert Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
abbrev hilbertClassField : IntermediateField K Ω :=
  (Modulus.one : Modulus K).rayClassField Ω
instance finiteDimensional_hilbertClassField : FiniteDimensional K (hilbertClassField K Ω) :=
  inferInstanceAs (FiniteDimensional K ((Modulus.one : Modulus K).rayClassField Ω))
instance isAbelianGalois_hilbertClassField : IsAbelianGalois K (hilbertClassField K Ω) :=
  inferInstanceAs (IsAbelianGalois K ((Modulus.one : Modulus K).rayClassField Ω))
def hilbertClassFieldArtinEquiv :
    ClassGroup (𝓞 K) ≃* (hilbertClassField K Ω ≃ₐ[K] hilbertClassField K Ω) :=
  Modulus.classGroupEquiv.symm.trans ((Modulus.one : Modulus K).rayClassArtinEquiv Ω)
end
end GroundTheory.Global


