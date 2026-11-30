-- Prove2me | Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
-- name    : Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:41:14.001823+00:00
-- url     : https://prove2.me/theorems/661cdd61-19c4-4f5d-ae94-753ace3ebe50
-- title:
--   Weight Families
-- statement:
--   Definitions and structural lemmas for Weight Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField
def OsRingOfIntegers (D : D7) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (𝓞 K ≃+* D.what₂.O)
def OsConcrete (D : D7) : Prop :=
  Function.Injective D.what₂.OtoLL ∧ ∃ K : IntermediateField ℚ D.what₂.LL,
    Set.range D.what₂.OtoLL = {x | x ∈ K ∧ IsIntegral ℤ x}
def zeroCuspModel (D : D7) (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) : Formalism.MainNotions.WeightFamilies.Prov D where
  KO := K
  eO := e
  Cusp := fun _ _ => PUnit
  Mlat := fun _ _ => ⊤
  supN := fun _ _ _ _ => 0
  supN_nonneg := fun _ _ _ _ => le_rfl
  supN_eq_zero := fun _ _ _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  supN_smul := fun _ _ _ _ _ => (mul_zero _).symm
  supN_add := fun _ _ _ _ _ => (add_zero (0 : ℝ)).symm.le
  l2NormAlt := fun _ _ _ _ => 0
  l2Norm_nonneg_bis := fun _ _ _ _ => le_rfl
  l2Norm_eq_zero_iff := fun _ _ _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  l2Norm_smul_alt := fun _ _ _ _ _ => (mul_zero _).symm
  l2Norm_add_le' := fun _ _ _ _ _ => (add_zero (0 : ℝ)).symm.le
  l2Norm_le_supNorm_alt := fun _ _ _ _ => le_rfl
  Cu := fun _ => Empty
  Xc := fun _ c => c.elim
  Xc_lat := fun _ c => c.elim
  FJt := fun _ _ _ _ => PUnit
  sg := fun _ _ _ _ => 0
end Formalism.MainNotions.DIV.Inh
end


