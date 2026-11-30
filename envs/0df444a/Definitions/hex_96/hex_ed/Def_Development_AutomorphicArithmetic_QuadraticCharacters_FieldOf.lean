-- Prove2me | Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
-- name    : Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:38:18.928868+00:00
-- url     : https://prove2.me/theorems/96ed5376-e786-5597-a62f-eeb82157b7f6
-- title:
--   Field Of
-- statement:
--   Definitions and structural lemmas for Field Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/FieldOf.lean

import Definitions.hex_74.hex_bd.Def_Development_AutomorphicArithmetic_QuadraticCharacters_MemRealCyclotomicSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace HostParam
namespace AbField
variable (E : AbField)
abbrev Cyc : Type := CyclotomicField E.N ℚ
instance : IsCyclotomicExtension {E.N} ℚ E.Cyc := CyclotomicField.isCyclotomicExtension E.N ℚ
noncomputable def cycGal : Gal(E.Cyc/ℚ) ≃* (ZMod E.N)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod E.N E.Cyc
noncomputable def field : IntermediateField ℚ E.Cyc :=
  IntermediateField.fixedField (E.H.comap E.cycGal.toMonoidHom)
instance : IsAbelianGalois ℚ E.Cyc := IsCyclotomicExtension.isAbelianGalois {E.N} ℚ E.Cyc
noncomputable instance : NumberField E.field := inferInstance
instance : IsAbelianGalois ℚ E.field := IsAbelianGalois.tower_bot ℚ E.field E.Cyc
noncomputable def galRes : (ZMod E.N)ˣ →* Gal(E.field/ℚ) :=
  (AlgEquiv.restrictNormalHom E.field).comp E.cycGal.symm.toMonoidHom
end AbField
end HostParam


