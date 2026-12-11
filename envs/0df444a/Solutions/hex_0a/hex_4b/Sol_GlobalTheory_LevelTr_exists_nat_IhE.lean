-- Prove2me | solution 1 for GlobalTheory.LevelTr.exists_nat_IhE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:25:51.974015+00:00
-- url     : https://prove2.me/submissions/d9eb3d9e-e2e6-4d1e-8255-5a5acdb3db00

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3

set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH
noncomputable section

theorem solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E) :
    ∃ c : ℕ, 0 < c ∧ ∀ t ∈ Formalism.MainNotions.StandardLatticesGL3.IhE D cc,
      Formalism.MainNotions.StandardLatticesGL3.inc D ((c : D.host.E) * r⁻¹) * t ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D := by
  have key : ∀ e : D.host.E, IsIntegral ℤ e → Formalism.MainNotions.StandardLatticesGL3.inc D e ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D := by
    intro e he
    unfold Formalism.MainNotions.StandardLatticesGL3.inc Formalism.MainNotions.StandardLatticesGL3.OhE
    unfold Formalism.UG.inclE Formalism.UG.tensInt
    apply Subring.subset_closure
    left
    have hmem : e ∈ Formalism.UG.intOE D.host.E := by
      unfold Formalism.UG.intOE
      exact ⟨⟨e, he⟩, rfl⟩
    exact ⟨⟨e, hmem⟩, rfl⟩
  -- clearing denominators of b ≠ 0
  have hnorm : ∀ b : 𝓞 D.host.E, b ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ q : 𝓞 D.host.E, (n : 𝓞 D.host.E) = b * q := by
    intro b hb
    refine ⟨Ideal.absNorm (Ideal.span {b}), Nat.pos_of_ne_zero ?_, ?_⟩
    · intro h
      rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h
      exact hb h
    · have := Ideal.absNorm_mem (Ideal.span {b})
      rw [Ideal.mem_span_singleton'] at this
      obtain ⟨q, hq⟩ := this
      exact ⟨q, by rw [← hq, mul_comm]⟩
  have hden : ∀ z : D.host.E, ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : D.host.E) * z) := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 D.host.E)) z
    have hb0 : (b : 𝓞 D.host.E) ≠ 0 := nonZeroDivisors.ne_zero b.2
    obtain ⟨n, hn, q, hq⟩ := hnorm b hb0
    refine ⟨n, hn, ?_⟩
    have hNE : ((n : ℕ) : D.host.E) = ((b : 𝓞 D.host.E) : D.host.E) * (q : D.host.E) := by
      have := congrArg (fun w : 𝓞 D.host.E => (w : D.host.E)) hq
      simpa using this
    have h2 : z * ((b : 𝓞 D.host.E) : D.host.E) = (a : D.host.E) := by
      simpa [Algebra.algebraMap_eq_smul_one] using hab
    have : ((n : ℕ) : D.host.E) * z = ((q * a : 𝓞 D.host.E) : D.host.E) := by
      rw [hNE]
      push_cast
      calc ((b : 𝓞 D.host.E) : D.host.E) * (q : D.host.E) * z
          = (q : D.host.E) * (z * ((b : 𝓞 D.host.E) : D.host.E)) := by ring
        _ = (q : D.host.E) * (a : D.host.E) := by rw [h2]
    rw [this]; exact (q * a : 𝓞 D.host.E).isIntegral_coe
  obtain ⟨y, hy0, hx'⟩ := hden r⁻¹
  obtain ⟨d, hd, hdfrac⟩ := (D.host.AA0).isFractional
  have hdne : (d : 𝓞 D.host.E) ≠ 0 := nonZeroDivisors.ne_zero hd
  obtain ⟨N, hN0, q, hq⟩ := hnorm d hdne
  refine ⟨y * N, Nat.mul_pos hy0 hN0, ?_⟩
  have hA : ∀ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
      IsIntegral ℤ ((N : D.host.E) * a) := by
    intro a ha
    obtain ⟨b, hb⟩ := hdfrac a ha
    have hbE : ((d : 𝓞 D.host.E) : D.host.E) * a = (b : D.host.E) := by
      simpa [Algebra.smul_def] using hb.symm
    have hNE : ((N : ℕ) : D.host.E) = ((d : 𝓞 D.host.E) : D.host.E) * (q : D.host.E) := by
      have := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) hq
      simpa using this
    have : ((N : ℕ) : D.host.E) * a = ((q * b : 𝓞 D.host.E) : D.host.E) := by
      rw [hNE]; push_cast; linear_combination (q : D.host.E) * hbE
    rw [this]
    exact (q * b : 𝓞 D.host.E).isIntegral_coe
  intro t ht
  induction ht using AddSubgroup.closure_induction with
  | mem y' hy =>
    obtain ⟨c0, hc0, a, ha, s, hs, rfl⟩ := hy
    have hc0i : IsIntegral ℤ (((c0 : D.host.K) : D.host.E)) := by
      have : IsIntegral ℤ (c0 : D.host.K) := c0.isIntegral_coe
      exact this.map (algebraMap D.host.K D.host.E).toIntAlgHom
    have hint : IsIntegral ℤ (((y * N : ℕ) : D.host.E) * r⁻¹ * (((c0 : D.host.K) : D.host.E) * a)) := by
      have : ((y * N : ℕ) : D.host.E) * r⁻¹ * (((c0 : D.host.K) : D.host.E) * a)
          = ((y : D.host.E) * r⁻¹) * ((c0 : D.host.K) : D.host.E) * ((N : D.host.E) * a) := by
        push_cast; ring
      rw [this]
      exact (hx'.mul hc0i).mul (hA a ha)
    have e1 := key _ hint
    have := Subring.mul_mem _ e1 hs
    simpa [map_mul, mul_assoc] using this
  | zero => simp
  | add u v _ _ hu hv =>
    rw [mul_add]; exact add_mem hu hv
  | neg u _ hu =>
    rw [mul_neg]; exact neg_mem hu
