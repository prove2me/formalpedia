-- Prove2me | solution 1 for GroundTheory.Global.sum_eq_sum_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:29:03.987457+00:00
-- url     : https://prove2.me/submissions/0fbdb989-8297-4838-bab6-ed3b7709b00a

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_72.hex_73.Thm_GroundTheory_Global_Artin_sum_mul_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
open Classical
namespace GroundTheory.Global
theorem _root_.solution {G : Type*} [Group G] [Fintype G] (H D : Subgroup G) (F : G → ℂ)
    (hF : ∀ x : G, ∀ h ∈ H, ∀ e ∈ D, F (h * x * e) = F x) :
    ∑ t : G, F t = ∑ q : DoubleCoset.Quotient (H : Set G) D,
      (Nat.card H * Nat.card D : ℂ) /
        Nat.card ((MulAut.conj q.out⁻¹ • H : Subgroup G).subgroupOf D) * F q.out := by
  rw [← Finset.sum_fiberwise Finset.univ (DoubleCoset.mk H D) F]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have key := sum_mul_mul_eq H D q.out F
  rw [DoubleCoset.out_eq'] at key
  have hE0 : (Nat.card ((MulAut.conj q.out⁻¹ • H : Subgroup G).subgroupOf D) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hL : ∑ h : H, ∑ e : D, F (h * q.out * e) = (Nat.card H * Nat.card D : ℂ) * F q.out := by
    rw [Finset.sum_congr rfl fun (h : H) _ ↦ Finset.sum_congr rfl fun (e : D) _ ↦ hF q.out h h.2 e e.2,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    ring
  rw [hL] at key
  rw [div_mul_eq_mul_div, key]
  field_simp
end GroundTheory.Global
