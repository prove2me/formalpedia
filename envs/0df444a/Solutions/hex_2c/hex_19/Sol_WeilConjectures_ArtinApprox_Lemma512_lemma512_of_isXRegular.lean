-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.lemma512_of_isXRegular
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:51.131294+00:00
-- url     : https://prove2.me/submissions/e92a8f7a-b2a9-494e-8c1e-de0044b9b1f6

import Mathlib
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_c7.hex_44.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy2
import Definitions.hex_02.hex_9e.Def_WeilConjectures_ArtinApprox_FormalOrderSubstitution
import Definitions.hex_9f.hex_a0.Def_WeilConjectures_ArtinApprox_Lemma512GenericHeavy
import Definitions.hex_6e.hex_2e.Def_WeilConjectures_ArtinApprox_Lemma512Heavy
import Definitions.hex_0a.hex_83.Def_WeilConjectures_ArtinApprox_Lemma512RestrictHeavy
import Theorems.hex_f0.hex_9c.Thm_WeilConjectures_ArtinApprox_Formal_map_modByMonic_eq_zero
import Theorems.hex_49.hex_ee.Thm_WeilConjectures_ArtinApprox_Lemma512_T_K_prime_exists_of_finite
import Theorems.hex_06.hex_ee.Thm_WeilConjectures_ArtinApprox_Lemma512_coeff_remPoly
import Theorems.hex_f4.hex_24.Thm_WeilConjectures_ArtinApprox_Lemma512_henselianLocalRing_restrictSub
import Theorems.hex_74.hex_78.Thm_WeilConjectures_ArtinApprox_Lemma512_isUnit_restrictSub_iff
import Theorems.hex_a7.hex_a7.Thm_WeilConjectures_ArtinApprox_Lemma512_Phi_Hgen
import Theorems.hex_02.hex_21.Thm_WeilConjectures_ArtinApprox_polynomials_le_of_forall_X_mem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.lemma512_of_isXRegular`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

local notation "𝕏" => MvPowerSeries.X

/-- Artin's Lemma 5.12 for an $x_0$-regular divisor -/
theorem _root_.solution {n : ℕ} (hT : T_K K n)
    (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [hR : HenselianLocalRing R]
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    {m r : ℕ} (g : MvPolynomial (Fin (n + 1) ⊕ Fin m) K)
    (f : Fin r → MvPolynomial (Fin (n + 1) ⊕ Fin m) K) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) K)
    {d : ℕ} (hreg : IsXRegular (MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g) d)
    (hdvd : ∀ i, MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ∣ MvPolynomial.aeval (Sum.elim 𝕏 ŷ) (f i))
    (c : ℕ) :
    ∃ yt : Fin m → R,
      (∀ i, ∃ h : R,
        MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) (f i) =
          MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) g *
            (h : MvPowerSeries (Fin (n + 1)) K)) ∧
      ∀ j, (yt j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈
        Ideal.span (Set.range (𝕏 : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K)) ^ c := by
  classical

  set c' := max c (d + 1) with hc'
  have hcc' : c ≤ c' := le_max_left _ _
  have hdc' : d < c' := lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right _ _)
  have h1c' : 1 ≤ c' := lt_of_le_of_lt (Nat.zero_le d) hdc'

  obtain ⟨P, u, hP, hPd, hu, hG⟩ := exists_weierstrassPreparation' hreg

  choose ŵ rr hrr hdiv using fun j ↦ exists_weierstrassDivision' hP (ŷ j)

  set bp : Option (Fin r) → MvPolynomial (Fin (n + 1) ⊕ Fin m) K := fun o ↦ o.elim g f with hbp
  have hdvdP : ∀ o, embedPoly K n P ∣ MvPolynomial.aeval (Sum.elim 𝕏 ŷ) (bp o) := by
    rintro (_ | i)
    · exact Dvd.intro u hG.symm
    · exact dvd_trans (Dvd.intro u hG.symm) (hdvd i)

  set vh : Vars m d → MvPowerSeries (Fin n) K :=
    Sum.elim (fun jl ↦ (rr jl.1).coeff jl.2) fun p ↦ P.coeff p with hvh
  have hystar : ∀ j, ystar vh j = embedPoly K n (rr j) := by
    intro j
    have h := hrr j
    rw [hPd] at h
    have h2 : (remPoly fun l : Fin d ↦ (rr j).coeff l) = rr j := remPoly_coeff_eq h
    rw [ystar_def, ← h2]
    rfl
  have hAvh : (Agen K n m d).map (spec vh).toRingHom = P := by
    rw [map_Agen]
    exact genPoly_coeff_eq hP.monic hPd

  have hdvd' : ∀ o, embedPoly K n P ∣ MvPolynomial.aeval (Sum.elim 𝕏 (ystar vh)) (bp o) := by
    intro o
    have h1 := aeval_sumElim_sub_mem_span_singleton (bp o) (y := ŷ) (y' := ystar vh)
      (a := embedPoly K n P) fun j ↦ ⟨ŵ j, by rw [hystar, hdiv j]; ring⟩
    have h2 := dvd_sub (hdvdP o) h1
    rwa [sub_sub_cancel] at h2
  have hvhsol : ∀ e, MvPolynomial.aeval (Sum.elim 𝕏 vh) (eqns (d := d) g f e) = 0 := by
    rintro ⟨o, l⟩
    have hP' : ((Agen K n m d).map (spec vh).toRingHom).IsDistinguishedAt
        (IsLocalRing.maximalIdeal _) := by rw [hAvh]; exact hP
    have hd' : embedPoly K n ((Agen K n m d).map (spec vh).toRingHom) ∣
        embedPoly K n ((Hgen K n m d (bp o)).map (spec vh).toRingHom) := by
      rw [hAvh, ← Φ_apply, WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen]
      exact hdvd' o
    have := map_modByMonic_eq_zero (spec vh).toRingHom (Agen_monic K n m d) hP' hd'
    have hc := congrArg (fun Q ↦ Polynomial.coeff Q l) this
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hc

  have := henselianLocalRing_restrictSub hmax
  obtain ⟨vtR, hvtsol, hvtc⟩ := WeilConjectures.ArtinApprox.Lemma512.T_K_prime.exists_of_finite (T_K_iff_T_K'.1 hT) (restrictSub R)
    (X_mem_restrictSub hX) (mem_maximalIdeal_restrictSub_iff hmax) (eqns (d := d) g f) vh
    hvhsol c'
  set vt : Vars m d → MvPowerSeries (Fin n) K := fun w ↦ (vtR w : MvPowerSeries (Fin n) K) with hvt
  have hvtmem : ∀ w, vt w ∈ restrictSub R := fun w ↦ (vtR w).2

  have hrem : ∀ o, (Hgen K n m d (bp o) %ₘ Agen K n m d).map (spec vt).toRingHom = 0 := by
    intro o
    refine Polynomial.ext fun l ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hl : l < d
    · exact hvtsol (o, ⟨l, hl⟩)
    · have hdeg : (Hgen K n m d (bp o) %ₘ Agen K n m d).degree < l := by
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ (Agen_monic K n m d)) ?_
        rw [Polynomial.degree_eq_natDegree (Agen_monic K n m d).ne_zero, natDegree_Agen]
        exact_mod_cast not_lt.1 hl
      rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg, map_zero]

  set Ã := Φ vt (Agen K n m d) with hÃ
  have hfac : ∀ o, MvPolynomial.aeval (Sum.elim 𝕏 (ystar vt)) (bp o) =
      Ã * Φ vt (Hgen K n m d (bp o) /ₘ Agen K n m d) := by
    intro o
    rw [← WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen]
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Hgen K n m d (bp o)) (Agen K n m d)]
    rw [map_add, map_mul, Φ_apply vt (_ %ₘ _), hrem o, map_zero, zero_add]

  have polyMem := coe_mem_of_forall_X_mem hX
  set ÃR : R := ⟨Ã, Φ_mem hX hvtmem _⟩ with hÃR
  set wt : Fin m → MvPowerSeries (Fin (n + 1)) K :=
    fun j ↦ ((MvPowerSeries.truncTotal c' (ŵ j) : MvPolynomial (Fin (n + 1)) K) :
      MvPowerSeries (Fin (n + 1)) K) with hwt
  set ystR : Fin m → R := fun j ↦ ⟨ystar vt j, ystar_mem hX hvtmem j⟩ with hystR
  set ytR : Fin m → R := fun j ↦ ÃR * ⟨wt j, polyMem _⟩ + ystR j with hytR
  set XR : Fin (n + 1) → R := fun i ↦ ⟨𝕏 i, hX i⟩ with hXR
  have hcoe : ∀ (z : Fin m → R) p, ((MvPolynomial.aeval (Sum.elim XR z) p : R) :
      MvPowerSeries (Fin (n + 1)) K) =
        MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (z j : MvPowerSeries (Fin (n + 1)) K)) p :=
    fun z p ↦ coe_aeval_sumElim hX z p

  have hmemJ : ∀ o, MvPolynomial.aeval (Sum.elim XR ytR) (bp o) ∈ Ideal.span {ÃR} := by
    intro o
    have h1 := Formal.aeval_sub_aeval_mem (bp o) (Ideal.span {ÃR}) (y := Sum.elim XR ytR)
      (y' := Sum.elim XR ystR) (by
        rintro (i | j)
        · simp
        · simp only [Sum.elim_inr, hytR, add_sub_cancel_right]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have h2 : MvPolynomial.aeval (Sum.elim XR ystR) (bp o) ∈ Ideal.span {ÃR} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨_, Φ_mem hX hvtmem (Hgen K n m d (bp o) /ₘ Agen K n m d)⟩, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, hcoe, mul_comm]
      exact (hfac o).symm
    have := (Ideal.span {ÃR}).add_mem h1 h2
    rwa [sub_add_cancel] at this

  have hPt : (Agen K n m d).map (spec vt).toRingHom = genPoly fun p ↦ vt (Sum.inr p) := map_Agen vt
  have hcoefA : ∀ l, ((Agen K n m d).map (spec vt).toRingHom).coeff l - P.coeff l ∈
      spanX (Fin n) K ^ c' := by
    intro l
    rw [hPt, ← genPoly_coeff_eq hP.monic hPd, coeff_genPoly, coeff_genPoly,
      add_sub_add_left_eq_sub]
    split_ifs with h
    · simpa [hvt, hvh] using hvtc (Sum.inr ⟨l, h⟩)
    · simp
  have hcongr : ∀ j, (ytR j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈ spanX (Fin (n + 1)) K ^ c' := by
    intro j
    have e : (ytR j : MvPowerSeries (Fin (n + 1)) K) - ŷ j =
        (Ã - embedPoly K n P) * wt j + embedPoly K n P * (wt j - ŵ j) +
          (ystar vt j - ystar vh j) := by
      simp only [hytR, Subalgebra.coe_add, Subalgebra.coe_mul, hÃR, hystR]
      rw [hystar j, hdiv j]
      ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_)
      (Ideal.mul_mem_left _ _ ?_)) ?_
    · rw [hÃ, Φ_apply]
      exact embedPoly_sub_mem_spanX_pow hcoefA
    · rw [← neg_sub, neg_mem_iff]
      exact sub_truncTotal_mem_spanX_pow c' (ŵ j)
    · rw [ystar_def, ystar_def]
      refine embedPoly_sub_mem_spanX_pow fun l ↦ ?_
      rw [coeff_remPoly, coeff_remPoly]
      split_ifs with h
      · simpa [hvt, hvh] using hvtc (Sum.inl (j, ⟨l, h⟩))
      · simp

  obtain ⟨vR, hvR⟩ := (Ideal.mem_span_singleton').1 (hmemJ none)
  have hgt : MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (ytR j : MvPowerSeries (Fin (n + 1)) K)) g =
      embedPoly K n ((Agen K n m d).map (spec vt).toRingHom) * (vR : MvPowerSeries (Fin (n + 1)) K) := by
    have hvR' : vR * ÃR = MvPolynomial.aeval (Sum.elim XR ytR) g := hvR
    rw [← hcoe, ← hvR', Subalgebra.coe_mul, mul_comm]
    rfl
  have hregt : IsXRegular
      (MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (ytR j : MvPowerSeries (Fin (n + 1)) K)) g) d :=
    hreg.of_sub_mem_spanX_pow (aeval_sumElim_sub_mem_spanX_pow g hcongr) hdc'
  have hdist : ((Agen K n m d).map (spec vt).toRingHom).IsDistinguishedAt
      (IsLocalRing.maximalIdeal _) :=
    isDistinguishedAt_of_coeff_sub_mem hP ((Agen_monic K n m d).map _)
      (by rw [(Agen_monic K n m d).natDegree_map, natDegree_Agen, hPd]) h1c' hcoefA
  have hvunit : IsUnit (vR : MvPowerSeries (Fin (n + 1)) K) :=
    isUnit_of_isXRegular_of_eq_embedPoly_mul hregt hdist
      (by rw [(Agen_monic K n m d).natDegree_map, natDegree_Agen]) hgt
  have hvRunit : IsUnit vR := by
    rw [← notMem_maximalIdeal, hmax]
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hvunit
    exact hvunit
  obtain ⟨V, hV⟩ := hvRunit

  refine ⟨ytR, fun i ↦ ?_, fun j ↦ Ideal.pow_le_pow_right hcc' (hcongr j)⟩
  obtain ⟨qR, hqR⟩ := (Ideal.mem_span_singleton').1 (hmemJ (some i))
  refine ⟨↑V⁻¹ * qR, ?_⟩
  have hf : MvPolynomial.aeval (Sum.elim XR ytR) (f i) =
      MvPolynomial.aeval (Sum.elim XR ytR) g * (↑V⁻¹ * qR) := by
    have hg : MvPolynomial.aeval (Sum.elim XR ytR) g = vR * ÃR := hvR.symm
    rw [hg, ← hV, show f i = bp (some i) from rfl, ← hqR]
    calc qR * ÃR = (↑V * ↑V⁻¹) * (qR * ÃR) := by rw [Units.mul_inv, one_mul]
      _ = ↑V * ÃR * (↑V⁻¹ * qR) := by ring
  have := congrArg (fun z : R ↦ (z : MvPowerSeries (Fin (n + 1)) K)) hf
  simp only [Subalgebra.coe_mul] at this
  rwa [hcoe, hcoe] at this

end WeilConjectures.ArtinApprox.Lemma512
end

end
