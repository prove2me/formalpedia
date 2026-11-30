-- Prove2me | solution 1 for GlobalTheory.FrameTangent.global_basis_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:34:20.402176+00:00
-- url     : https://prove2.me/submissions/546e0605-e87b-400e-8ad9-9810cb388879

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open GlobalTheory GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FrameTangent
theorem _root_.solution {E : Type} [Field E] [NumberField E] {K S M : Type} [Field K] [CharZero K]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module S M] {J : Type} [Fintype J] [DecidableEq J]
    (χ : J → (E →+* K)) (hχ : Function.Injective χ)
    (hcard : Fintype.card J = Module.finrank ℚ E) (ρ : 𝓞 E →+* Module.End S M) {mult : J → ℕ}
    (U : (Σ σ, Fin (mult σ)) → M)
    (hU : ∀ σ i (a : 𝓞 E), ρ a (U ⟨σ, i⟩) = algebraMap K S (χ σ (a : E)) • U ⟨σ, i⟩)
    (hb : ∀ σ (W : M), (∀ a : 𝓞 E, ρ a W = algebraMap K S (χ σ (a : E)) • W) →
      ∃! c : Fin (mult σ) → S, ∑ i, c i • U ⟨σ, i⟩ = W)
    (W : M) : ∃! a : (Σ σ, Fin (mult σ)) → S, ∑ ℓ, a ℓ • U ℓ = W := by
  classical
  have hcardI : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) = Fintype.card J := by
    rw [hcard, ← RingOfIntegers.rank, Module.finrank_eq_card_chooseBasisIndex]
  let b : Module.Basis J ℤ (𝓞 E) := (RingOfIntegers.basis E).reindex (Fintype.equivOfCardEq hcardI)
  let κ : K →+* S := algebraMap K S
  let χ' : J → (𝓞 E →+* K) := fun σ => (χ σ).comp (algebraMap (𝓞 E) E)
  have hχ' : ∀ σ (y : 𝓞 E), χ' σ y = χ σ (y : E) := fun σ y => rfl
  let A : Matrix J J K := fun σ j => χ' σ (b j)

  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    refine hc0 ?_
    have hψ : Function.Injective fun σ => ((χ' σ : 𝓞 E →+* K) : 𝓞 E →* K) := by
      intro σ τ h
      apply hχ
      apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E))
      ext y
      exact DFunLike.congr_fun h y
    have hli := (linearIndependent_monoidHom (𝓞 E) K).comp _ hψ
    rw [Fintype.linearIndependent_iff] at hli
    have hcj : ∀ j, ∑ σ, c σ * χ' σ (b j) = 0 := fun j => by
      simpa [Matrix.vecMul, dotProduct, A] using congrFun hc j
    have hsum : ∀ y : 𝓞 E, ∑ σ, c σ * χ' σ y = 0 := by
      intro y
      calc ∑ σ, c σ * χ' σ y = ∑ σ, c σ * χ' σ (∑ j, b.repr y j • b j) := by rw [b.sum_repr y]
        _ = ∑ j, (b.repr y j : K) * ∑ σ, c σ * χ' σ (b j) := by
            simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
        _ = 0 := by simp [hcj]
    funext σ
    refine hli c ?_ σ
    funext y
    simpa [Finset.sum_apply] using hsum y
  let B : Matrix J J K := A⁻¹
  have hAB : ∀ σ τ, ∑ k, A σ k * B k τ = if σ = τ then 1 else 0 := fun σ τ => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hBA : ∀ j k, ∑ τ, B j τ * A τ k = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

  let P : J → M → M := fun σ V => ∑ j, κ (B j σ) • ρ (b j) V
  have hPadd : ∀ τ (F : J → M), P τ (∑ σ, F σ) = ∑ σ, P τ (F σ) := by
    intro τ F
    simp only [P, map_sum, Finset.smul_sum]
    exact Finset.sum_comm
  have hρ : ∀ (y : 𝓞 E) (V : M), ρ y V = ∑ τ, κ (χ' τ y) • P τ V := by
    intro y V
    have e1 : ∀ τ, χ' τ y = ∑ k, (b.repr y k : K) * A τ k := fun τ => by
      conv_lhs => rw [← b.sum_repr y]
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, A]
    have hy : ∀ j, ∑ τ, χ' τ y * B j τ = (b.repr y j : K) := by
      intro j
      calc ∑ τ, χ' τ y * B j τ = ∑ τ, ∑ k, (b.repr y k : K) * (B j τ * A τ k) := by
            simp only [e1, Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k, (b.repr y k : K) * ∑ τ, B j τ * A τ k := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
        _ = (b.repr y j : K) := by
            simp only [hBA, mul_ite, _root_.mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    calc ρ y V = ρ (∑ j, b.repr y j • b j) V := by rw [b.sum_repr y]
      _ = ∑ j, κ (b.repr y j : K) • ρ (b j) V := by
          simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
            map_intCast, Int.cast_smul_eq_zsmul]
      _ = ∑ j, κ (∑ τ, χ' τ y * B j τ) • ρ (b j) V := by simp only [hy]
      _ = ∑ τ, κ (χ' τ y) • P τ V := by
          simp only [P, Finset.smul_sum, smul_smul, map_sum, Finset.sum_smul, map_mul]
          exact Finset.sum_comm
  have hPeig : ∀ σ V (a : 𝓞 E), ρ a (P σ V) = algebraMap K S (χ σ (a : E)) • P σ V := by
    intro σ V a
    calc ρ a (P σ V) = ∑ k, κ (B k σ) • ρ (a * b k) V := by
          simp only [P, map_sum, map_smul, map_mul, Module.End.mul_apply]
      _ = ∑ k, ∑ ν, κ (B k σ * (χ' ν a * A ν k)) • P ν V := by
          simp only [hρ, Finset.smul_sum, smul_smul, ← map_mul, A]
      _ = ∑ ν, κ (χ' ν a * ∑ k, A ν k * B k σ) • P ν V := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, map_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun k _ => by congr 2; ring
      _ = algebraMap K S (χ σ (a : E)) • P σ V := by
          rw [Finset.sum_eq_single σ]
          · rw [hAB, if_pos rfl, _root_.mul_one]
            rfl
          · intro ν _ hν
            rw [hAB, if_neg hν, mul_zero, map_zero, zero_smul]
          · intro h
            exact absurd (Finset.mem_univ σ) h
  have hPZ : ∀ σ τ (Z : M), (∀ a : 𝓞 E, ρ a Z = algebraMap K S (χ σ (a : E)) • Z) →
      P τ Z = if σ = τ then Z else 0 := by
    intro σ τ Z hZ
    calc P τ Z = ∑ j, κ (A σ j * B j τ) • Z := by
          simp only [P, hZ, smul_smul]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, map_mul]; rfl
      _ = κ (∑ j, A σ j * B j τ) • Z := by rw [map_sum, Finset.sum_smul]
      _ = if σ = τ then Z else 0 := by
          rw [hAB]; split_ifs <;> simp
  have hPsum : ∑ τ, P τ W = W := by
    have := hρ 1 W
    simp only [map_one, Module.End.one_apply, one_smul] at this
    exact this.symm
  have hYeig : ∀ (a : (Σ σ, Fin (mult σ)) → S) σ (c : 𝓞 E),
      ρ c (∑ i, a ⟨σ, i⟩ • U ⟨σ, i⟩) = algebraMap K S (χ σ (c : E)) • ∑ i, a ⟨σ, i⟩ • U ⟨σ, i⟩ := by
    intro a σ c
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hU, smul_comm]
  have hproj : ∀ (a : (Σ σ, Fin (mult σ)) → S), ∑ ℓ, a ℓ • U ℓ = W →
      ∀ τ, ∑ i, a ⟨τ, i⟩ • U ⟨τ, i⟩ = P τ W := by
    intro a ha τ
    rw [← ha, Fintype.sum_sigma, hPadd, Finset.sum_eq_single τ]
    · rw [hPZ τ τ _ (hYeig a τ), if_pos rfl]
    · intro σ _ hστ
      rw [hPZ σ τ _ (hYeig a σ), if_neg hστ]
    · intro h
      exact absurd (Finset.mem_univ τ) h
  have hex : ∀ σ, ∃! c : Fin (mult σ) → S, ∑ i, c i • U ⟨σ, i⟩ = P σ W := fun σ => hb σ (P σ W) (hPeig σ W)
  choose c hc using fun σ => (hex σ).exists
  refine ⟨fun ℓ => c ℓ.1 ℓ.2, ?_, ?_⟩
  · show ∑ ℓ, c ℓ.1 ℓ.2 • U ℓ = W
    rw [Fintype.sum_sigma]
    simp only [hc]
    exact hPsum
  · intro a' ha'
    funext ℓ
    obtain ⟨σ, i⟩ := ℓ
    have := (hex σ).unique (hproj a' ha' σ) (hc σ)
    exact congrFun this i
end GlobalTheory.FrameTangent
