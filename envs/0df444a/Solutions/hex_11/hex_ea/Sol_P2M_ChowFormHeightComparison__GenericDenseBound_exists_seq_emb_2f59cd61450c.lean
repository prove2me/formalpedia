-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:57.146372+00:00
-- url     : https://prove2.me/submissions/f4f896d4-7854-4713-aeff-6fb2c33bf134

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
import Theorems.hex_30.hex_03.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_continuous_aeval_4812336a3fa9
import Theorems.hex_5c.hex_74.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b
import Theorems.hex_62.hex_5c.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_exists_int_mul_4801cef1f7db
import Theorems.hex_65.hex_a2.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_aeval_map_int_31ef9090dcc4
import Theorems.hex_fb.hex_d8.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_hom_aeval_28a60363bdf1
import Theorems.hex_05.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_continuous_aeval_9170a0851d8e
import Theorems.hex_44.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_continuous_aeval_e3fd01398676


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
namespace ChowFormHeightComparison₂.GenericDenseBound
theorem _root_.solution {B Ω : Type} [CommRing B] [IsDomain B] [Algebra.FiniteType ℤ B] [Field Ω] [CharZero Ω]
    [Algebra B Ω] [IsFractionRing B Ω] (x : B →+* ℂ) :
    ∃ ρ : ℕ → Ω →+* ℂ, ∀ b : B, Tendsto (fun m => ρ m (algebraMap B Ω b)) atTop (𝓝 (x b)) := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℤ B)
  let a : Fin n → B := fun i => π (X i)
  have hπa : ∀ g, π g = aeval a g := fun g => by
    have : π = aeval a := MvPolynomial.algHom_ext fun i => by simp [a]
    rw [this]
  let φ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Ω := aeval fun i => algebraMap B Ω (a i)
  let P : Ideal (MvPolynomial (Fin n) ℚ) := RingHom.ker φ
  have hP : P.IsPrime := RingHom.ker_isPrime φ
  have hmem : ∀ g : MvPolynomial (Fin n) ℤ, map (Int.castRingHom ℚ) g ∈ P ↔ π g = 0 := fun g => by
    rw [RingHom.mem_ker]
    show aeval _ _ = 0 ↔ _
    rw [aeval_map_int, ← hom_aeval (algebraMap B Ω) a g, ← hπa]
    exact map_eq_zero_iff _ (IsFractionRing.injective B Ω)
  have hz₀ : ∀ g ∈ P, aeval (fun i => x (a i)) g = 0 := fun g hg => by
    obtain ⟨N, g', hN, e⟩ := exists_int_mul g
    have h1 : π g' = 0 := (hmem g').1 (e ▸ P.mul_mem_left _ hg)
    have h2 : aeval (fun i => x (a i)) (map (Int.castRingHom ℚ) g') = 0 := by
      rw [aeval_map_int, ← hom_aeval x a g', ← hπa, h1, map_zero]
    rw [e, map_mul, map_natCast] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hN)
  obtain ⟨z, hz, hl⟩ := generic_dense P hP hz₀
  have hker : ∀ m g, aeval (z m) g = 0 ↔ π g = 0 := fun m g => by
    rw [← hmem, ← hz m, aeval_map_int]
  have hex : ∀ m, ∃ r : B →+* ℂ, ∀ g, r (π g) = aeval (z m) g := fun m =>
    ⟨RingHom.liftOfSurjective (π : MvPolynomial (Fin n) ℤ →+* B) hπ
      ⟨(aeval (z m) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℂ), fun g hg => (hker m g).2 hg⟩,
      fun g => RingHom.liftOfSurjective_comp_apply _ _ _ g⟩
  choose r hr using hex
  have hinj : ∀ m, Function.Injective (r m) := fun m => by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨g, rfl⟩ := hπ b
    exact (hker m g).1 ((hr m g).symm.trans hb)
  refine ⟨fun m => IsFractionRing.lift (hinj m), fun b => ?_⟩
  obtain ⟨g, rfl⟩ := hπ b
  have h1 := ((continuous_aeval (map (Int.castRingHom ℚ) g)).tendsto _).comp hl
  simp only [IsFractionRing.lift_algebraMap, hr]
  rw [hπa, hom_aeval x a g, ← aeval_map_int]
  refine h1.congr fun m => ?_
  exact aeval_map_int _ _
end ChowFormHeightComparison₂.GenericDenseBound
