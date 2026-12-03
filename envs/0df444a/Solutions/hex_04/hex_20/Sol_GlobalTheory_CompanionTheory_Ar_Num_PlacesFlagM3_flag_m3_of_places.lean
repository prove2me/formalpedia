-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.flag_m3_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T03:57:27.615747+00:00
-- url     : https://prove2.me/submissions/b6acd201-70bb-4a52-bcac-3090f8efab7f

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_ck_cast
import Theorems.hex_96.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_cycNum_transfer
import Theorems.hex_2c.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_bracket_isHomogeneous
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_9c.hex_62.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_psumExpansion_217a129f2629
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution {O₀ : Type} [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀]
    {Λ : Type} [Fintype Λ] {O : Λ → Type} [∀ l, CommRing (O l)] [∀ l, IsDomain (O l)]
    [∀ l, IsDiscreteValuationRing (O l)] (P₀ : Ideal (MRing ι O₀)) (P : ∀ l, Ideal (MRing ι (O l)))
    (fd : Λ → ℕ) (D p j : ℕ) (φ : Equiv.Perm (Ψ ⊕ Ψ)) (T₀ : LocPair ι O₀ (Ψ × Fin N))
    (T : ∀ l, LocPair ι (O l) (Ψ × Fin N)) (hx : ∀ l, (T l).x = T₀.x) (hx' : ∀ l, (T l).x' = T₀.x')
    (hf : ∀ i (L : List (K → ℤ)), L.length = D → cycList (divCycle P₀ (T₀.f i)) L =
      ∑ l, (fd l : ℤ) * cycList (divCycle (P l) ((T l).f i)) L)
    (hg : ∀ i (L : List (K → ℤ)), L.length = D → cycList (divCycle P₀ (T₀.g i)) L =
      ∑ l, (fd l : ℤ) * cycList (divCycle (P l) ((T l).g i)) L)
    (hp : ∀ L : List (K → ℤ), L.length = D → cycList (divCycle P₀ (C (p : O₀))) L =
      ∑ l, (fd l : ℤ) * cycList (divCycle (P l) (C (p : O l))) L)
    (hloc : ∀ l, FlagChernComparison (P l) D p j φ (T l)) : FlagChernComparison P₀ D p j φ T₀ := by
  intro τ k hk Q hQ
  have hQ' : k - 1 + Q.length = D := by omega
  have hloc' := fun l => hloc l τ k hk Q hQ
  rw [cycNum_transfer _ _ fd D hp _ (bracket_isHomogeneous j φ p k τ) Q hQ', ck_cast]
  have hG : ∀ i, (MvPolynomial.map (Int.castRingHom ℝ)
      (psumExpansion N k i)).IsHomogeneous (k - 1) := fun i =>
    (isHomogeneous_psumExpansion N k i).map _
  have hterm : ∀ l, cycNum (divCycle (P l) (C (p : O l))) T₀.x (bracket j φ p k τ) Q =
      (((((T l).comp fun i : Fin N => (τ, i)).ck (P l) k Q : ℤ)) : ℝ) := by
    intro l
    rw [hloc' l, hx l]
  simp only [hterm, ck_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e₁ := cycNum_transfer _ _ fd D (hf (τ, i)) (Sum.elim (T₀.x ∘ fun i : Fin N => (τ, i))
    (T₀.x' ∘ fun i : Fin N => (τ, i))) (hG i) Q hQ'
  have e₂ := cycNum_transfer _ _ fd D (hg (τ, i)) (Sum.elim (T₀.x ∘ fun i : Fin N => (τ, i))
    (T₀.x' ∘ fun i : Fin N => (τ, i))) (hG i) Q hQ'
  simp only [LocPair.comp, Function.comp_apply, hx, hx']
  rw [e₁, e₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
