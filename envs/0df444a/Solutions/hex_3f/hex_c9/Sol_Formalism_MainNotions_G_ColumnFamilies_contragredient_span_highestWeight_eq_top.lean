-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.contragredient_span_highestWeight_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:37:11.727913+00:00
-- url     : https://prove2.me/submissions/2f4f5006-8b06-4137-bb97-ac36c696889c

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
import Theorems.hex_3c.hex_0b.Thm_Formalism_MainNotions_G_ColumnFamilies_highestWeightSpace_eq_span_highestWeightVector
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_54.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_dualOperators_apply
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_highest_weight_findim
import Theorems.hex_b3.hex_58.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_stable_contains_eq_top
import Theorems.hex_8f.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_scalar
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) [CharZero (KK O)] {E : GLOps n (KK O) V} {mu : Fin n → ℤ} {v : V}
    {v' : Module.Dual (KK O) V} (hI : IsIrrHW E mu v) (hv0 : v' ≠ 0) :
    Submodule.span (KK O) {x | ∃ u ∈ Umon (dualOps E), x = u v'} = ⊤ := by
  have hfd : FiniteDimensional (KK O) V := irreducible_highest_weight_findim hI
  set G' : Submodule (KK O) (Module.Dual (KK O) V) :=
    Submodule.span (KK O) {x | ∃ u ∈ Umon (dualOps E), x = u v'} with hG'
  have hG'st : ∀ a b, ∀ φ ∈ G', dualOps E a b φ ∈ G' := by
    intro a b φ hφ
    induction hφ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      exact Submodule.subset_span ⟨dualOps E a b * u,
        Submonoid.mul_mem _ (Submonoid.subset_closure ⟨(a, b), rfl⟩) hu, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hv'G : v' ∈ G' := Submodule.subset_span ⟨1, Submonoid.one_mem _, rfl⟩
  set Z : Submodule (KK O) V := G'.dualCoannihilator with hZ
  have hZst : ∀ a b, ∀ x ∈ Z, E a b x ∈ Z := by
    intro a b x hx
    rw [hZ, Submodule.mem_dualCoannihilator] at hx ⊢
    intro φ hφ
    have := hx _ (hG'st a b φ hφ)
    rw [dualOperators_apply, neg_eq_zero] at this
    exact this
  obtain ⟨Z', hc, hZ'st⟩ := weight_condition_from_integral_form D (KK O) V n E hI.1 Z hZst
  have hvtop : v ∈ Z ⊔ Z' := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨z, hz, z', hz', hsum⟩ := Submodule.mem_sup.1 hvtop
  have hzw : z ∈ weightSp E mu := by
    rw [mem_weightSpace_iff_diag_scalar]
    intro a
    have h1 : E a a z - (mu a : KK O) • z ∈ Z := Submodule.sub_mem _ (hZst a a z hz) (Submodule.smul_mem _ _ hz)
    have h2 : E a a z' - (mu a : KK O) • z' ∈ Z' :=
      Submodule.sub_mem _ (hZ'st a a z' hz') (Submodule.smul_mem _ _ hz')
    have h3 : (E a a z - (mu a : KK O) • z) + (E a a z' - (mu a : KK O) • z') = 0 := by
      have := mem_weightSpace_iff_diag_scalar.1 hI.2.2.1.2.1 a
      rw [← hsum, map_add, smul_add] at this
      rw [← sub_eq_zero] at this
      rw [← this]
      abel
    have h4 : E a a z - (mu a : KK O) • z = -(E a a z' - (mu a : KK O) • z') := eq_neg_of_add_eq_zero_left h3
    have h5 : E a a z - (mu a : KK O) • z ∈ Z ⊓ Z' := ⟨h1, h4 ▸ Submodule.neg_mem _ h2⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h5
    exact sub_eq_zero.1 h5
  obtain ⟨c, hcz⟩ := highestWeightSpace_eq_span_highestWeightVector hI hzw
  have hZbot : Z = ⊥ := by
    by_cases hc0 : c = 0
    · have hvZ' : v ∈ Z' := by
        rw [← hsum, hcz, hc0, zero_smul, zero_add]
        exact hz'
      have htop := irreducible_stable_contains_eq_top hI hZ'st hvZ'
      have := hc.inf_eq_bot
      rwa [htop, inf_top_eq] at this
    · exfalso
      have hvZ : v ∈ Z := by
        have : v = c⁻¹ • z := by rw [hcz, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ hz
      have htop := irreducible_stable_contains_eq_top hI hZst hvZ
      apply hv0
      ext x
      have hx : x ∈ Z := htop ▸ Submodule.mem_top
      rw [hZ, Submodule.mem_dualCoannihilator] at hx
      exact hx v' hv'G
  have h6 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := G')
  rw [← hZ, hZbot, Submodule.dualAnnihilator_bot] at h6
  exact h6.symm
end Formalism.MainNotions.G.ColumnFamilies
