-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:34.388089+00:00
-- url     : https://prove2.me/submissions/e4cc5af4-fa0b-49fb-a142-ff4b7b37765c

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff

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
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution {S L : Type} [CommRing S] [CommRing L] (φ : S →+* L) (W' : Ideal L) [W'.IsPrime] (J : Ideal S)
    (hs : ∀ b, ∃ a s, φ s ∉ W' ∧ b * φ s = φ a) (hJ : RingHom.ker φ ≤ J) :
    localMult (J.map φ) W' = localMult J (W'.comap φ) := by
  have hW : (W'.comap φ).IsPrime := Ideal.comap_isPrime _ _
  rw [localMult, localMult, dif_pos hW, dif_pos ‹W'.IsPrime›]
  congr 1
  set SW := Localization.AtPrime (W'.comap φ)
  set LW := Localization.AtPrime W'
  let ψ : SW →+* LW := Localization.localRingHom (W'.comap φ) W' φ rfl
  have hψ (a : S) : ψ (algebraMap S SW a) = algebraMap L LW (φ a) := Localization.localRingHom_to_map _ _ _ _ a
  have hu (s : S) (h : φ s ∉ W') : IsUnit (algebraMap S SW s) :=
    IsLocalization.map_units SW (⟨s, h⟩ : (W'.comap φ).primeCompl)
  have h1 (b : L) : algebraMap L LW b ∈ ψ.range := by
    obtain ⟨a, s, h, e⟩ := hs b
    obtain ⟨v, hv⟩ := (hu s h).exists_right_inv
    refine ⟨algebraMap S SW a * v, ?_⟩
    rw [map_mul, hψ, ← e, map_mul, ← hψ, mul_assoc, ← map_mul, hv, map_one, mul_one]
  have hsurj : Function.Surjective ψ := fun x => by
    obtain ⟨⟨b, b'⟩, e⟩ := IsLocalization.surj W'.primeCompl x
    obtain ⟨a, s, h, e'⟩ := hs b'
    have ha : φ a ∉ W' := e' ▸ fun hm => (‹W'.IsPrime›.mem_or_mem hm).elim b'.2 h
    obtain ⟨v, hv⟩ := (hu a ha).exists_right_inv
    obtain ⟨y, hy⟩ := h1 b
    refine ⟨y * algebraMap S SW s * v, ?_⟩
    have hv' := congrArg ψ hv
    rw [map_mul, hψ, ← e', map_mul, map_one] at hv'
    rw [map_mul, map_mul, hy, hψ, ← e]
    linear_combination x * hv'
  let := ψ.toAlgebra
  have hJ' : (J.map φ).map (algebraMap L LW) = (J.map (algebraMap S SW)).map ψ := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun a => (hψ a).symm
  have hker : RingHom.ker ψ ≤ J.map (algebraMap S SW) := fun x hx => by
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (W'.comap φ).primeCompl x
    have h0 : algebraMap L LW (φ a) = 0 := by
      rw [← hψ, ← e, map_mul, (RingHom.mem_ker).1 hx, zero_mul]
    obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff W'.primeCompl LW _).1 h0
    obtain ⟨a', s', h, e'⟩ := hs b
    have ha : φ a' ∉ W' := e' ▸ fun hm => (‹W'.IsPrime›.mem_or_mem hm).elim b.2 h
    have h2 : a' * a ∈ J := hJ ((RingHom.mem_ker).2 (by
      rw [map_mul, ← e']; linear_combination φ s' * hb))
    have h3 := Ideal.mem_map_of_mem (algebraMap S SW) h2
    rw [map_mul, ← e] at h3
    exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units SW s)).1
      ((Ideal.unit_mul_mem_iff_mem _ (hu a' ha)).1 h3)
  rw [hJ', ← Module.length_eq_of_surjective (S := SW) (R := LW) hsurj]
  let χ : SW →ₗ[SW] LW ⧸ (J.map (algebraMap S SW)).map ψ :=
    (Ideal.Quotient.mkₐ SW _).toLinearMap ∘ₗ Algebra.linearMap SW LW
  have hχ : Function.Surjective χ := Ideal.Quotient.mk_surjective.comp hsurj
  have hk : LinearMap.ker χ = J.map (algebraMap S SW) := by
    ext x
    change Ideal.Quotient.mk _ (ψ x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hsurj,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker]
  rw [← (χ.quotKerEquivOfSurjective hχ).length_eq, hk]
end ChowFormHeightComparison₂.CF.A
