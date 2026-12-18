-- Prove2me | solution 1 for GlobalTheory.UPel.HT.PTors.card_torsion_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:32:15.316694+00:00
-- url     : https://prove2.me/submissions/9d5735d1-a40f-47a5-ba06-cfc756d222b3

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsion
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
import Theorems.hex_23.hex_f7.Thm_Formalism_HC_Der_principal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_SS_MaxUnr_one_lt_card
import Theorems.hex_98.hex_77.Thm_GlobalTheory_TateFree_natCard_eq_pow_finrank
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_torsion_pow_card
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.PTors
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT.PTors
theorem _root_.solution {F : Type} [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M]
    (w : Ideal (𝓞 F)) (hmax : w.IsMaximal) (hne : w ≠ ⊥) (h : ℕ)
    (hdiv : ∀ c : 𝓞 F, c ≠ 0 → Function.Surjective (fun g : M => c • g))
    (hcount : ∀ (H : ℕ) (c : 𝓞 F), c ≠ 0 → w ^ H = Ideal.span {c} →
      Nat.card {g : M // c • g = 0} = Nat.card (𝓞 F ⧸ w) ^ (H * h)) :
    Nat.card (Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w) ^ h := by
  have hwnz : w ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero hne
  set H := orderOf (ClassGroup.mk0 ⟨w, hwnz⟩) with hH
  have hH0 : 0 < H := orderOf_pos _
  have hpowz : w ^ H ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hne)
  have hprin : Submodule.IsPrincipal (w ^ H) := by
    rw [← ClassGroup.mk0_eq_one_iff hpowz]
    have : (⟨w ^ H, hpowz⟩ : nonZeroDivisors (Ideal (𝓞 F))) = ⟨w, hwnz⟩ ^ H := rfl
    rw [this, map_pow, hH, pow_orderOf_eq_one]
  obtain ⟨c, hcgen⟩ := hprin.principal
  have hspan : w ^ H = Ideal.span {c} := hcgen
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hspan
    exact pow_ne_zero _ hne hspan
  have hTH : Nat.card (Submodule.torsionBySet (𝓞 F) M ((w ^ H : Ideal (𝓞 F)) : Set (𝓞 F))) =
      Nat.card (𝓞 F ⧸ w) ^ (H * h) := by
    rw [← hcount H c hc0 hspan, hspan, Submodule.torsionBySet_span_singleton_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => Submodule.mem_torsionBy_iff c g)
  have hq : 1 < Nat.card (𝓞 F ⧸ w) := by
    have hfin : Finite (𝓞 F ⧸ w) := by
      apply Nat.finite_of_card_ne_zero
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ne, Ideal.absNorm_eq_zero_iff]
      exact hne
    letI := Ideal.Quotient.field w
    exact Finite.one_lt_card
  have hTHfin : Finite (Submodule.torsionBySet (𝓞 F) M ((w ^ H : Ideal (𝓞 F)) : Set (𝓞 F))) := by
    apply Nat.finite_of_card_ne_zero
    rw [hTH]
    exact pow_ne_zero _ (by omega)
  have hsub : Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F)) ≤
      Submodule.torsionBySet (𝓞 F) M ((w ^ H : Ideal (𝓞 F)) : Set (𝓞 F)) :=
    Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_self hH0.ne')
  have hT1fin : Finite (Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F))) :=
    Finite.of_injective _ (Submodule.inclusion_injective hsub)
  letI := Ideal.Quotient.field w
  haveI : Module.Finite (𝓞 F ⧸ w) (Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F))) :=
    Module.Finite.of_finite
  set h' := Module.finrank (𝓞 F ⧸ w) (Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F))) with hh'
  have hT1 : Nat.card (Submodule.torsionBySet (𝓞 F) M (w : Set (𝓞 F))) =
      Nat.card (𝓞 F ⧸ w) ^ h' := Module.natCard_eq_pow_finrank
  have hall := GlobalTheory.torsion_pow_card F M w h' hmax hne hdiv hT1 H
  rw [hTH] at hall
  have he : H * h = H * h' := Nat.pow_right_injective hq hall
  rw [hT1, Nat.eq_of_mul_eq_mul_left hH0 he]
end GlobalTheory.UPel.HT.PTors
