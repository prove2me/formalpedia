-- Prove2me | Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:14.390637+00:00
-- url     : https://prove2.me/theorems/f2caea11-09c7-53b0-965c-738d6e07f6cf
-- title:
--   Invariant Defs
-- statement:
--   Definitions and structural lemmas for Invariant Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean

import Mathlib
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_c6.hex_da.Thm_GroundTheory_LocalField_exists_isPrimitiveRoot_card_pow_sub_one
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
section Root
noncomputable def unramifiedRoot (n : ℕ+) : Ω :=
  haveI := IsSepClosure.sep_closed F (K := Ω)
  (exists_isPrimitiveRoot_card_pow_sub_one (K := F) (Ksep := Ω) n.ne_zero).choose
theorem isPrimitiveRoot_unramifiedRoot (n : ℕ+) :
    IsPrimitiveRoot (unramifiedRoot F Ω n) (Nat.card 𝓀[F] ^ (n : ℕ) - 1) :=
  haveI := IsSepClosure.sep_closed F (K := Ω)
  (exists_isPrimitiveRoot_card_pow_sub_one (K := F) (Ksep := Ω) n.ne_zero).choose_spec
noncomputable def unramifiedLevel (n : ℕ+) : IntermediateField F Ω :=
  F⟮unramifiedRoot F Ω n⟯
theorem isUnramifiedSubextension_unramifiedLevel (n : ℕ+) :
    IsUnramifiedSubextension (unramifiedLevel F Ω n) :=
  (isUnramifiedSubextension_adjoin n.ne_zero (isPrimitiveRoot_unramifiedRoot F Ω n)).1
instance finiteDimensional_unramifiedLevel (n : ℕ+) :
    FiniteDimensional F (unramifiedLevel F Ω n) :=
  (isUnramifiedSubextension_unramifiedLevel F Ω n).1
instance isGalois_unramifiedLevel (n : ℕ+) : IsGalois F (unramifiedLevel F Ω n) :=
  IsUnramifiedSubextension.isGalois (isUnramifiedSubextension_unramifiedLevel F Ω n)
end Root
section Structure
variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
instance isUnramified_unramifiedLevel (n : ℕ+) : IsUnramified F (unramifiedLevel F Ω n) :=
  ⟨IsUnramifiedSubextension.ramificationIndex_eq_one (isUnramifiedSubextension_unramifiedLevel F Ω n)⟩
noncomputable def unramifiedLevelInv (n : ℕ+) :
    groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2 →+ QZ :=
  (unramifiedInv F (unramifiedLevel F Ω n)).comp
    (h2GalUnitsAddEquiv F (unramifiedLevel F Ω n)).toAddMonoidHom
noncomputable def brauerInvFun (x : galoisBrauerGroup F Ω) : QZ :=
  open Classical in
  if h : ∃ (n : ℕ+) (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2),
      (brauerInflation (unramifiedLevel F Ω n)).hom y = x then
    unramifiedLevelInv F Ω h.choose h.choose_spec.choose
  else 0
end Structure
end GroundTheory.ProfCoh


