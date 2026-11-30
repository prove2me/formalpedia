-- Prove2me | solution 1 for EthierKurtz.time_inhomogeneous_diffusion_well_posed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:14:35.314474+00:00
-- url     : https://prove2.me/submissions/5de78dec-adf6-40aa-aa5e-f0f4379bbeb5

import Theorems.hex_b5.hex_1b.Thm_EthierKurtz_time_inhomogeneous_diffusion_exists
import Theorems.hex_88.hex_98.Thm_EthierKurtz_time_inhomogeneous_diffusion_one_dim_unique
import Theorems.hex_44.hex_98.Thm_EthierKurtz_tid_fdd_unique_of_shifted_one_dim_unique

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (helliptic : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, t ≤ T →
        ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
          ε ≤ inner ℝ θ (a (t, x) θ))
    (hspatial : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ < δ →
          ∀ t : ℝ≥0, t ≤ T → ‖a (t, y) - a (t, x)‖ < ε)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X ∧
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ (n : ℕ) (t : Fin n → ℝ≥0),
                  Measure.map (fun w i => X (t i) w) P =
                    Measure.map (fun w i => Y (t i) w) Q := by
  -- one-dimensional uniqueness for every time-shifted coefficient pair
  have h1 : ∀ (r : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
              (fun z => b (r + z.1, z.2)) ν P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
                  (fun z => b (r + z.1, z.2)) ν Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
    intro r ν hν
    have hshift : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (r + z.1, z.2)) :=
      (measurable_const.add measurable_fst).prodMk measurable_snd
    have hcont : Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (r + z.1, z.2)) := by
      fun_prop
    refine EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique d
      (fun z => a (r + z.1, z.2)) (fun z => b (r + z.1, z.2))
      (ha.comp hshift) (hb.comp hshift)
      (fun z u v => hsym _ u v) (fun z u => hnonneg _ u) ?_ ?_ ?_ ?_ ν
    · intro C hC
      obtain ⟨M, hM⟩ := hlocal _ (hC.image hcont)
      exact ⟨M, fun z hz => hM _ ⟨z, hz, rfl⟩⟩
    · intro x T hT
      obtain ⟨ε, hε, hε'⟩ := helliptic x (r + T) (lt_of_lt_of_le hT le_add_self)
      exact ⟨ε, hε, fun t ht θ hθ => hε' (r + t) (add_le_add_right ht r) θ hθ⟩
    · intro x T hT ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hspatial x (r + T) (lt_of_lt_of_le hT le_add_self) ε hε
      exact ⟨δ, hδ, fun y hy t ht => hδ' y hy (r + t) (add_le_add_right ht r)⟩
    · obtain ⟨K, hK⟩ := hgrowth
      exact ⟨K, fun t x => hK (r + t) x⟩
  obtain ⟨Ω, m, P, hP, X, hX⟩ := EthierKurtz.time_inhomogeneous_diffusion_exists d a b ha hb
    hsym hnonneg hlocal helliptic hspatial hgrowth μ
  refine ⟨Ω, m, P, hP, X, hX, ?_⟩
  intro Ω' m' Q hQ Y hY n t
  exact EthierKurtz.tid_fdd_unique_of_shifted_one_dim_unique d a b h1 μ Ω m P hP X hX
    Ω' m' Q hQ Y hY n t
