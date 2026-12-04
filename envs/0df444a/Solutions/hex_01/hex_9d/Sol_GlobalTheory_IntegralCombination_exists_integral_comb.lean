-- Prove2me | solution 1 for GlobalTheory.IntegralCombination.exists_integral_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:28:33.33353+00:00
-- url     : https://prove2.me/submissions/ea6ffd66-2a4f-4a71-95e8-24bdba46260b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_5c.hex_06.Thm_GlobalTheory_IntegralCombination_toF_ne_zero
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
variable {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] [Algebra (FractionRing V) F]
variable {MF : Type} [AddCommGroup MF] [Module F MF] {Ix : Type} {n : ℕ}
namespace GlobalTheory.IntegralCombination
theorem _root_.solution [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
    {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v) {M : Type} [AddCommGroup M] [Module V M]
    (π : M →ₛₗ[toF V F] MF) (w : Fin n → Ix → V) (σ : Fin n → M)
    (h0 : ∀ b : Fin n → V, (∀ i, ∑ p, b p * w p i = 0) → π (∑ p, b p • σ p) = 0)
    (hd : ∀ (b : Fin n → V) (r : V) (u : Ix → V), r ≠ 0 → (∀ i, ∑ p, b p * w p i = r * u i) →
      ∃ τ, ∑ p, b p • σ p = r • τ)
    (c : Fin n → F) (hc : ∀ i, (0 : WithTop ℚ) ≤ v (∑ p, c p * toF V F (w p i))) :
    ∃ (m : ℕ) (c' : Fin m → F) (τ : Fin m → M), (∀ l, (0 : WithTop ℚ) ≤ v (c' l)) ∧
      ∑ p, c p • π (σ p) = ∑ l, c' l • π (τ l) := by
  obtain ⟨m, c', a, u, h1, h2, h3⟩ := GlobalTheory.SatLin.main V ϖ hϖ F v hv Ix n w c hc
  have key : ∀ l, ∃ τ, π τ = ∑ p, algebraMap (FractionRing V) F (a l p) • π (σ p) := fun l => by
    obtain ⟨r, b, hr, hb⟩ := exists_denom (a l)
    obtain ⟨τ, hτ⟩ := hd b r (u l) hr fun i => by
      apply IsFractionRing.injective V (FractionRing V)
      rw [map_sum, map_mul, h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_mul, hb, _root_.mul_assoc]
    refine ⟨τ, smul_right_injective MF (toF_ne_zero (F := F) hr) ?_⟩
    have h4 := congrArg π hτ
    rw [map_smulₛₗ, map_sum] at h4
    show toF V F r • π τ = toF V F r • _
    rw [← h4, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [map_smulₛₗ, smul_smul, RingHom.comp_apply, RingHom.comp_apply, hb, map_mul]
  choose τ hτ using key
  refine ⟨m, c', τ, h1, ?_⟩
  have h5 := sum_eq_zero w (fun p => π (σ p)) (fun b hb => by
      rw [← h0 b hb, map_sum]
      exact Finset.sum_congr rfl fun p _ => (map_smulₛₗ π _ _).symm)
    (fun p => c p - ∑ l, c' l * algebraMap (FractionRing V) F (a l p)) fun i => by
      simp only [sub_mul, Finset.sum_sub_distrib, RingHom.comp_apply, h3, h2, map_sum, map_mul, Finset.sum_mul,
        Finset.mul_sum, _root_.mul_assoc]
      rw [Finset.sum_comm, sub_self]
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at h5
  rw [h5]
  simp only [hτ, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
end GlobalTheory.IntegralCombination
