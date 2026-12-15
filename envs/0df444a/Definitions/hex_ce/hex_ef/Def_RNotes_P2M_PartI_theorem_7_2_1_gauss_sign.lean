-- Prove2me | Definitions.hex_ce.hex_ef.Def_RNotes_P2M_PartI_theorem_7_2_1_gauss_sign
-- name    : RNotes_P2M_PartI_theorem_7_2_1_gauss_sign
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:01:41.381378+00:00
-- url     : https://prove2.me/theorems/ceef43fe-628d-5809-8c96-a1924cd994b4
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_gauss_sign
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_gauss_sign` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_gauss_sign of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
import Definitions.hex_67.hex_6d.Def_RNotes_P2M_PartI_theorem_7_2_1_gauss_crt
import Definitions.hex_7a.hex_86.Def_RNotes_P2M_PartI_theorem_7_2_1_gauss_quad

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The Gauss sum sign for odd real primitive characters

`ch07Gauss k χ = I * √k` for every odd real primitive character `χ mod k`, via a CRT
decomposition into primitive components, the local classification (Legendre symbol mod p,
χ₄ mod 4, χ₈ / χ₈' mod 8) and an induction on odd moduli using Jacobi reciprocity.

The analytic input is the clean-room quadratic Gauss sum of
`RNotes.P2M.PartI.theorem_7_2_1_gauss_quad`; the CRT product formula is adapted from
openai/math, Apache-2.0.
-/
open RamanujanLostNotebook.PartI
open scoped BigOperators
open Finset
open RNotes.P2M.PartI.Lemma731
open RNotes.P2M.PartI.GaussQuad

namespace RNotes.P2M.PartI.GaussSign

noncomputable section

/-- The u-component: χ evaluated at the CRT lift that is ≡ n mod u and ≡ 1 mod v. -/
noncomputable def crtPart (u v : ℕ) (huv : u.Coprime v) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  χ (Nat.chineseRemainder huv n 1).val

lemma crtPart_eq {u v : ℕ} {χ : ℕ → ℝ} (hc : ch07Character (u * v) χ) (huv : u.Coprime v)
    {x n : ℕ} (h1 : x ≡ n [MOD u]) (h2 : x ≡ 1 [MOD v]) :
    crtPart u v huv χ n = χ x := by
  rw [crtPart]
  exact (periodic_eq_of_modEq hc.2.2.1
    (Nat.chineseRemainder_modEq_unique huv h1 h2)).symm

lemma crtPart_eq' {u v : ℕ} {χ : ℕ → ℝ} (hc : ch07Character (u * v) χ) (huv : u.Coprime v)
    {x n : ℕ} (h1 : x ≡ 1 [MOD u]) (h2 : x ≡ n [MOD v]) :
    crtPart v u huv.symm χ n = χ x := by
  have hc' : ch07Character (v * u) χ := by simpa [mul_comm] using hc
  rw [crtPart]
  exact (periodic_eq_of_modEq hc'.2.2.1
    (Nat.chineseRemainder_modEq_unique huv.symm h2 h1)).symm

lemma crtPart_character {u v : ℕ} {χ : ℕ → ℝ} (hu : 0 < u) (huv : u.Coprime v)
    (hc : ch07Character (u * v) χ) : ch07Character u (crtPart u v huv χ) := by
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crtPart_eq hc huv (Nat.ModEq.refl 1) (Nat.ModEq.refl 1)]
    exact hc.2.1
  · intro n
    have h1 : (Nat.chineseRemainder huv (n + u) 1).val ≡ n [MOD u] := by
      refine (Nat.chineseRemainder huv (n + u) 1).prop.1.trans ?_
      exact (Nat.add_modulus_modEq_iff).2 (Nat.ModEq.refl n)
    have h2 : (Nat.chineseRemainder huv (n + u) 1).val ≡ 1 [MOD v] :=
      (Nat.chineseRemainder huv (n + u) 1).prop.2
    rw [crtPart, ← crtPart_eq hc huv h1 h2]
  · intro m n
    have hm : crtPart u v huv χ m = χ ((Nat.chineseRemainder huv m 1).val) := rfl
    have hn : crtPart u v huv χ n = χ ((Nat.chineseRemainder huv n 1).val) := rfl
    have hmn : crtPart u v huv χ (m * n)
        = χ ((Nat.chineseRemainder huv m 1).val * (Nat.chineseRemainder huv n 1).val) := by
      apply crtPart_eq hc huv
      · exact ((Nat.chineseRemainder huv m 1).prop.1).mul
          ((Nat.chineseRemainder huv n 1).prop.1)
      · have h := ((Nat.chineseRemainder huv m 1).prop.2).mul
            ((Nat.chineseRemainder huv n 1).prop.2)
        simpa using h
    rw [hm, hn, hmn, hc.2.2.2.1]
  · intro n
    have hx1 : (Nat.chineseRemainder huv n 1).val ≡ n [MOD u] :=
      (Nat.chineseRemainder huv n 1).prop.1
    have hx2 : (Nat.chineseRemainder huv n 1).val ≡ 1 [MOD v] :=
      (Nat.chineseRemainder huv n 1).prop.2
    have hgcd_u : Nat.gcd ((Nat.chineseRemainder huv n 1).val) u = Nat.gcd n u := hx1.gcd_eq
    have hgcd_v : Nat.gcd ((Nat.chineseRemainder huv n 1).val) v = 1 := by
      rw [hx2.gcd_eq]; simp
    have hcop : Nat.gcd ((Nat.chineseRemainder huv n 1).val) (u * v) ≠ 1
        ↔ Nat.gcd n u ≠ 1 := by
      have h1 : Nat.Coprime ((Nat.chineseRemainder huv n 1).val) (u * v)
          ↔ Nat.Coprime n u := by
        rw [Nat.coprime_mul_iff_right]
        have hxu : Nat.Coprime ((Nat.chineseRemainder huv n 1).val) u
            ↔ Nat.Coprime n u := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hgcd_u]
        have hxv : Nat.Coprime ((Nat.chineseRemainder huv n 1).val) v := by
          rw [Nat.coprime_iff_gcd_eq_one, hgcd_v]
        rw [hxu]
        exact ⟨fun h => h.1, fun h => ⟨h, hxv⟩⟩
      have h1' := h1
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one] at h1'
      exact not_iff_not.mpr h1'
    rw [crtPart, hc.2.2.2.2.1]
    exact hcop
  · intro n
    exact hc.2.2.2.2.2 ((Nat.chineseRemainder huv n 1).val)

lemma crtPart_character' {u v : ℕ} {χ : ℕ → ℝ} (hv : 0 < v) (huv : u.Coprime v)
    (hc : ch07Character (u * v) χ) : ch07Character v (crtPart v u huv.symm χ) := by
  have hc' : ch07Character (v * u) χ := by simpa [mul_comm] using hc
  exact crtPart_character hv huv.symm hc'

lemma crtPart_mul {u v : ℕ} {χ : ℕ → ℝ} (hc : ch07Character (u * v) χ) (huv : u.Coprime v)
    (n : ℕ) : χ n = crtPart u v huv χ n * crtPart v u huv.symm χ n := by
  let x₁ := (Nat.chineseRemainder huv n 1).val
  let x₂ := (Nat.chineseRemainder huv.symm n 1).val
  have hx₁u : x₁ ≡ n [MOD u] := (Nat.chineseRemainder huv n 1).prop.1
  have hx₁v : x₁ ≡ 1 [MOD v] := (Nat.chineseRemainder huv n 1).prop.2
  have hx₂u : x₂ ≡ 1 [MOD u] := (Nat.chineseRemainder huv.symm n 1).prop.2
  have hx₂v : x₂ ≡ n [MOD v] := (Nat.chineseRemainder huv.symm n 1).prop.1
  have h1 : x₁ * x₂ ≡ n [MOD u] := by
    simpa using hx₁u.mul hx₂u
  have h2 : x₁ * x₂ ≡ n [MOD v] := by
    simpa using hx₁v.mul hx₂v
  have hmod : x₁ * x₂ ≡ n [MOD u * v] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (a := x₁ * x₂) (b := n) huv).1 ⟨h1, h2⟩
  have hχ : χ (x₁ * x₂) = χ n := periodic_eq_of_modEq hc.2.2.1 hmod
  change χ n = χ x₁ * χ x₂
  rw [← hc.2.2.2.1]
  exact hχ.symm

lemma crtPart_primitive {u v : ℕ} {χ : ℕ → ℝ} (hu1 : 1 < u) (hv1 : 1 < v)
    (huv : u.Coprime v) (hp : ch07Primitive (u * v) χ) :
    ch07Primitive u (crtPart u v huv χ) := by
  have hu : 0 < u := by omega
  have hcu : ch07Character u (crtPart u v huv χ) := crtPart_character hu huv hp.1
  refine ⟨hcu, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hcv : ch07Character v (crtPart v u huv.symm χ) :=
      crtPart_character (by omega) huv.symm (by simpa [mul_comm] using hp.1)
    refine hp.2.2 v (Nat.dvd_mul_left v u) (by omega) (by nlinarith)
      ⟨crtPart v u huv.symm χ, hcv, ?_⟩
    intro n hn
    have hnu : Nat.gcd n u = 1 := by
      have hdvd : Nat.gcd n u ∣ Nat.gcd n (u * v) :=
        gcd_dvd_gcd (dvd_refl n) (Nat.dvd_mul_right u v)
      rw [hn] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hχu : crtPart u v huv χ n = 1 := by
      rcases hcu.2.2.2.2.2 n with h1 | h0 | h1
      · exact absurd h1 (h n hnu)
      · exfalso
        exact ((hcu.2.2.2.2.1 n).mp h0) hnu
      · exact h1
    have hfac := crtPart_mul hp.1 huv n
    rw [hχu, one_mul] at hfac
    exact hfac.symm
  · intro d hd hdpos hdlt hex
    rcases hex with ⟨ψ, hψ, hψeq⟩
    have hcv : ch07Character v (crtPart v u huv.symm χ) :=
      crtPart_character (by omega) huv.symm (by simpa [mul_comm] using hp.1)
    have hψ' : ch07Character (d * v) (fun n => ψ n * crtPart v u huv.symm χ n) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Nat.mul_pos hdpos (by omega)
      · change ψ 1 * crtPart v u huv.symm χ 1 = 1
        have h1 : ψ 1 = 1 := hψ.2.1
        have h2 : crtPart v u huv.symm χ 1 = 1 := by
          rw [crtPart_eq' (by simpa [mul_comm] using hp.1) huv
            (Nat.ModEq.refl 1) (Nat.ModEq.refl 1)]
          exact hp.1.2.1
        rw [h1, h2, one_mul]
      · intro n
        change ψ (n + d * v) * crtPart v u huv.symm χ (n + d * v)
          = ψ n * crtPart v u huv.symm χ n
        have h1 : ψ (n + d * v) = ψ n := periodic_add_mul hψ.2.2.1 n v
        have h2 : crtPart v u huv.symm χ (n + d * v) = crtPart v u huv.symm χ n := by
          rw [mul_comm d v]
          exact periodic_add_mul hcv.2.2.1 n d
        rw [h1, h2]
      · intro m n
        change ψ (m * n) * crtPart v u huv.symm χ (m * n)
          = ψ m * crtPart v u huv.symm χ m * (ψ n * crtPart v u huv.symm χ n)
        rw [hψ.2.2.2.1, hcv.2.2.2.1]
        ring
      · intro n
        change ψ n * crtPart v u huv.symm χ n = 0 ↔ Nat.gcd n (d * v) ≠ 1
        have h1 : ψ n = 0 ↔ Nat.gcd n d ≠ 1 := hψ.2.2.2.2.1 n
        have h2 : crtPart v u huv.symm χ n = 0 ↔ Nat.gcd n v ≠ 1 := hcv.2.2.2.2.1 n
        have hgcd : Nat.gcd n (d * v) = 1 ↔ Nat.gcd n d = 1 ∧ Nat.gcd n v = 1 := by
          have h : Nat.Coprime n (d * v) ↔ Nat.Coprime n d ∧ Nat.Coprime n v :=
            Nat.coprime_mul_iff_right
          rw [← Nat.coprime_iff_gcd_eq_one, ← Nat.coprime_iff_gcd_eq_one,
              ← Nat.coprime_iff_gcd_eq_one]
          exact h
        rw [mul_eq_zero, h1, h2]
        tauto
      · intro n
        change ψ n * crtPart v u huv.symm χ n = -1 ∨
          ψ n * crtPart v u huv.symm χ n = 0 ∨ ψ n * crtPart v u huv.symm χ n = 1
        have h1 := hψ.2.2.2.2.2 n
        have h2 := hcv.2.2.2.2.2 n
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          simp [h1, h2]
    have heq : ∀ n, Nat.gcd n (u * v) = 1 →
        (fun n => ψ n * crtPart v u huv.symm χ n) n = χ n := by
      intro n hn
      change ψ n * crtPart v u huv.symm χ n = χ n
      have hnu : Nat.gcd n u = 1 := by
        have hdvd : Nat.gcd n u ∣ Nat.gcd n (u * v) :=
          gcd_dvd_gcd (dvd_refl n) (Nat.dvd_mul_right u v)
        rw [hn] at hdvd
        exact Nat.dvd_one.mp hdvd
      rw [hψeq n hnu, ← crtPart_mul hp.1 huv n]
    exact hp.2.2 (d * v) (Nat.mul_dvd_mul_right hd v) (Nat.mul_pos hdpos (by omega))
      (Nat.mul_lt_mul_of_pos_right hdlt (by omega))
      ⟨fun n => ψ n * crtPart v u huv.symm χ n, hψ', heq⟩

lemma crtPart_primitive' {u v : ℕ} {χ : ℕ → ℝ} (hu1 : 1 < u) (hv1 : 1 < v)
    (huv : u.Coprime v) (hp : ch07Primitive (u * v) χ) :
    ch07Primitive v (crtPart v u huv.symm χ) := by
  have hp' : ch07Primitive (v * u) χ := by simpa [mul_comm] using hp
  exact crtPart_primitive hv1 hu1 huv.symm hp'

lemma crtPart_neg_one {u v : ℕ} {χ : ℕ → ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u.Coprime v) (hc : ch07Character (u * v) χ) :
    crtPart u v huv χ (u * v - 1) = crtPart u v huv χ (u - 1) := by
  have hcu := crtPart_character hu huv hc
  have h : u * v - 1 = (u - 1) + u * (v - 1) := by
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := by omega
    have huv : u ≤ u * v := by
      calc u = u * 1 := (mul_one u).symm
        _ ≤ u * v := Nat.mul_le_mul_left u hv1
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  rw [h]
  exact periodic_add_mul hcu.2.2.1 (u - 1) (v - 1)

lemma unit_val {k : ℕ} {χ : ℕ → ℝ} (hc : ch07Character k χ) (n : ℕ)
    (h : Nat.gcd n k = 1) : χ n = 1 ∨ χ n = -1 := by
  have hnz : χ n ≠ 0 := by
    intro h0
    exact (hc.2.2.2.2.1 n).mp h0 h
  rcases hc.2.2.2.2.2 n with h1 | h0 | h1
  · exact Or.inr h1
  · exact absurd h0 hnz
  · exact Or.inl h1

/-- Dropping the modulus from `p^(a+2)` to `p^(a+1)` when the kernel on
`1 + t p^(a+1)` is trivial. -/
theorem character_of_kernel_trivial {p a : ℕ} {χ : ℕ → ℝ} (hp : p.Prime)
    (hc : ch07Character (p ^ (a + 2)) χ)
    (htriv : ∀ t, χ (1 + t * p ^ (a + 1)) = 1) :
    ch07Character (p ^ (a + 1)) χ := by
  have hp0 : 0 < p := hp.pos
  have hppos : 0 < p ^ (a + 1) := pow_pos hp0 _
  have hpdiv : p ∣ p ^ (a + 1) := dvd_pow (dvd_refl p) (by omega : a + 1 ≠ 0)
  have gcd_ne_one_of_dvd : ∀ m, p ∣ m → Nat.gcd m (p ^ (a + 2)) ≠ 1 := by
    intro m hm h
    have hpdvd : p ∣ 1 := by
      rw [← h]
      exact Nat.dvd_gcd hm (dvd_pow (dvd_refl p) (by omega : a + 2 ≠ 0))
    exact hp.ne_one (Nat.dvd_one.mp hpdvd)
  have gcd_eq_one_of_not_dvd : ∀ m, ¬ p ∣ m → Nat.gcd m (p ^ (a + 2)) = 1 := by
    intro m hm
    have hcop : Nat.Coprime m (p ^ (a + 2)) := by
      rw [Nat.coprime_pow_right_iff (by omega : 0 < a + 2), Nat.coprime_comm]
      exact (hp.coprime_iff_not_dvd).2 hm
    exact Nat.coprime_iff_gcd_eq_one.mp hcop
  have hper : ∀ n, χ (n + p ^ (a + 1)) = χ n := by
    intro n
    by_cases hpn : p ∣ n
    · have hz1 : χ (n + p ^ (a + 1)) = 0 := by
        rw [hc.2.2.2.2.1]
        exact gcd_ne_one_of_dvd _ (dvd_add hpn hpdiv)
      have hz2 : χ n = 0 := by
        rw [hc.2.2.2.2.1]
        exact gcd_ne_one_of_dvd _ hpn
      rw [hz1, hz2]
    · have hn2 : ¬ p ∣ n + p ^ (a + 1) := by
        intro h
        exact hpn (by
          have h' := Nat.dvd_sub h hpdiv
          simpa using h')
      have hcopn : Nat.Coprime n (p ^ (a + 2)) := by
        rw [Nat.coprime_pow_right_iff (by omega : 0 < a + 2), Nat.coprime_comm]
        exact (hp.coprime_iff_not_dvd).2 hpn
      let n' := ((n : ZMod (p ^ (a + 2)))⁻¹).val
      have hnn' : n * n' ≡ 1 [MOD p ^ (a + 2)] := by
        have h := ZMod.mul_val_inv (m := n) (n := p ^ (a + 2)) hcopn
        rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h
        simpa [n'] using h
      have h1 : n * n' * p ^ (a + 1) ≡ p ^ (a + 1) [MOD p ^ (a + 2)] := by
        simpa using Nat.ModEq.mul_right (p ^ (a + 1)) hnn'
      have h2 : n * (1 + n' * p ^ (a + 1)) ≡ n + p ^ (a + 1) [MOD p ^ (a + 2)] := by
        have hring : n * (1 + n' * p ^ (a + 1)) = n + n * n' * p ^ (a + 1) := by ring
        rw [hring]
        exact (Nat.ModEq.refl n).add h1
      have hχeq : χ (n * (1 + n' * p ^ (a + 1))) = χ (n + p ^ (a + 1)) :=
        periodic_eq_of_modEq hc.2.2.1 h2
      have hχmul : χ (n * (1 + n' * p ^ (a + 1))) = χ n := by
        rw [hc.2.2.2.1, htriv n', mul_one]
      rw [← hχeq]
      exact hχmul
  refine ⟨hppos, hc.2.1, hper, hc.2.2.2.1, ?_, hc.2.2.2.2.2⟩
  · intro n
    rw [hc.2.2.2.2.1]
    have h1 : Nat.gcd n (p ^ (a + 1)) = 1 ↔ Nat.gcd n (p ^ (a + 2)) = 1 := by
      have hc1 : Nat.Coprime n (p ^ (a + 1)) ↔ Nat.Coprime n p :=
        Nat.coprime_pow_right_iff (by omega : 0 < a + 1) n p
      have hc2 : Nat.Coprime n (p ^ (a + 2)) ↔ Nat.Coprime n p :=
        Nat.coprime_pow_right_iff (by omega : 0 < a + 2) n p
      have := hc1.trans hc2.symm
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one] at this
    exact not_iff_not.mpr h1.symm

/-- The kernel `1 + t p^(a+1)` is trivial for an odd prime `p`. -/
theorem kernel_trivial_odd {p a : ℕ} {χ : ℕ → ℝ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : ch07Character (p ^ (a + 2)) χ) :
    ∀ t, χ (1 + t * p ^ (a + 1)) = 1 := by
  obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
  intro t
  let s := t * (j + 1)
  let w := 1 + s * (2 * j + 1) ^ (a + 1)
  have hw2 : w ^ 2 = (1 + t * (2 * j + 1) ^ (a + 1))
      + (2 * j + 1) ^ (a + 2) * (t + s ^ 2 * (2 * j + 1) ^ a) := by
    dsimp [w, s]
    rw [show a + 2 = a + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hmod : w ^ 2 ≡ 1 + t * (2 * j + 1) ^ (a + 1) [MOD (2 * j + 1) ^ (a + 2)] := by
    rw [hw2, add_comm (1 + t * (2 * j + 1) ^ (a + 1))]
    exact (Nat.modulus_mul_add_modEq_iff).2 (Nat.ModEq.refl _)
  have hpdiv : (2 * j + 1) ∣ (2 * j + 1) ^ (a + 1) :=
    dvd_pow (dvd_refl (2 * j + 1)) (by omega : a + 1 ≠ 0)
  have hwmod : w ≡ 1 [MOD (2 * j + 1)] := by
    dsimp [w]
    exact (Nat.add_modEq_left_iff).2 (dvd_mul_of_dvd_right hpdiv s)
  have hgcdw : Nat.gcd w (2 * j + 1) = 1 := by
    rw [hwmod.gcd_eq]; simp
  have hnotdvd : ¬ (2 * j + 1) ∣ w := by
    intro h
    have hg : (2 * j + 1) ∣ Nat.gcd w (2 * j + 1) :=
      (Nat.dvd_gcd_iff).mpr ⟨h, dvd_refl _⟩
    rw [hgcdw] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hcop_w : Nat.Coprime w ((2 * j + 1) ^ (a + 2)) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < a + 2), Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).2 hnotdvd
  have hval := unit_val hc w hcop_w
  have hsq : χ w ^ 2 = 1 := by
    rcases hval with h | h <;> rw [h] <;> norm_num
  have hχw2 : χ (w ^ 2) = χ (1 + t * (2 * j + 1) ^ (a + 1)) :=
    periodic_eq_of_modEq hc.2.2.1 hmod
  rw [← hχw2, pow_two, hc.2.2.2.1, ← pow_two, hsq]

/-- The kernel `1 + t 2^(b+3)` is trivial. -/
theorem kernel_trivial_two {b : ℕ} {χ : ℕ → ℝ}
    (hc : ch07Character (2 ^ (b + 4)) χ) :
    ∀ t, χ (1 + t * 2 ^ (b + 3)) = 1 := by
  intro t
  let w := 1 + t * 2 ^ (b + 2)
  have hw2 : w ^ 2 = (1 + t * 2 ^ (b + 3)) + 2 ^ (b + 4) * (t ^ 2 * 2 ^ b) := by
    dsimp [w]
    rw [show b + 4 = b + 3 + 1 by omega, pow_succ, pow_succ, pow_succ]
    ring
  have hmod : w ^ 2 ≡ 1 + t * 2 ^ (b + 3) [MOD 2 ^ (b + 4)] := by
    rw [hw2, add_comm (1 + t * 2 ^ (b + 3))]
    exact (Nat.modulus_mul_add_modEq_iff).2 (Nat.ModEq.refl _)
  have hpdiv : 2 ∣ 2 ^ (b + 2) := dvd_pow (dvd_refl 2) (by omega : b + 2 ≠ 0)
  have hwmod : w ≡ 1 [MOD 2] := by
    dsimp [w]
    exact (Nat.add_modEq_left_iff).2 (dvd_mul_of_dvd_right hpdiv t)
  have hgcdw : Nat.gcd w 2 = 1 := by
    rw [hwmod.gcd_eq]; simp
  have hnotdvd : ¬ 2 ∣ w := by
    intro h
    have hg : 2 ∣ Nat.gcd w 2 :=
      (Nat.dvd_gcd_iff).mpr ⟨h, dvd_refl _⟩
    rw [hgcdw] at hg
    omega
  have hcop_w : Nat.Coprime w (2 ^ (b + 4)) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < b + 4), Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd).2 hnotdvd
  have hval := unit_val hc w hcop_w
  have hsq : χ w ^ 2 = 1 := by
    rcases hval with h | h <;> rw [h] <;> norm_num
  have hχw2 : χ (w ^ 2) = χ (1 + t * 2 ^ (b + 3)) :=
    periodic_eq_of_modEq hc.2.2.1 hmod
  rw [← hχw2, pow_two, hc.2.2.2.1, ← pow_two, hsq]

/-- An odd prime power that carries a primitive real character has exponent one. -/
theorem odd_prime_power_exp_one {p a : ℕ} {χ : ℕ → ℝ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hχ : ch07Primitive (p ^ a) χ) : a = 1 := by
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha2
  have htriv : ∀ t, χ (1 + t * p ^ (b + 1)) = 1 := by
    intro t
    have := kernel_trivial_odd (p := p) (a := b) hp hp2
      (by simpa [show 2 + b = b + 2 by omega] using hχ.1)
    simpa [show b + 1 = 1 + b by omega] using this t
  have hchar : ch07Character (p ^ (b + 1)) χ :=
    character_of_kernel_trivial (p := p) (a := b) hp
      (by simpa [show 2 + b = b + 2 by omega] using hχ.1) htriv
  exact hχ.2.2 (p ^ (b + 1)) (pow_dvd_pow p (by omega)) (pow_pos hp.pos _)
    (pow_lt_pow_right₀ hp.one_lt (by omega)) ⟨χ, hchar, fun n _ => rfl⟩

/-- A power of two that carries a primitive real character is `4` or `8`. -/
theorem two_power_exp {a : ℕ} {χ : ℕ → ℝ} (hχ : ch07Primitive (2 ^ a) χ) :
    a = 2 ∨ a = 3 := by
  by_contra h
  push Not at h
  have hcases : a = 0 ∨ a = 1 ∨ 4 ≤ a := by omega
  rcases hcases with rfl | rfl | ha4
  · obtain ⟨n, hgn, hn⟩ := hχ.2.1
    have h1 : χ n = χ 0 := by
      rw [periodic_eq_mod hχ.1.2.2.1 n, show (2:ℕ)^0 = 1 by norm_num, Nat.mod_one]
    have h0 : χ 0 = χ 1 := (hχ.1.2.2.1 0).symm
    rw [h1, h0, hχ.1.2.1] at hn
    norm_num at hn
  · obtain ⟨n, hgn, hn⟩ := hχ.2.1
    have hodd : n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hne : n % 2 ≠ 0 := by
        intro h0
        have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
        have : 2 ∣ 1 := by
          rw [← hgn]
          exact Nat.dvd_gcd h2dvd (dvd_refl 2)
        omega
      omega
    have h1 : χ n = χ 1 := by
      rw [periodic_eq_mod hχ.1.2.2.1 n, show (2:ℕ)^1 = 2 by norm_num, hodd]
    rw [h1, hχ.1.2.1] at hn
    norm_num at hn
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha4
    have htriv : ∀ t, χ (1 + t * 2 ^ (b + 3)) = 1 := by
      intro t
      have := kernel_trivial_two (b := b)
        (by simpa [show 4 + b = b + 4 by omega] using hχ.1)
      simpa [show b + 3 = 3 + b by omega] using this t
    have hchar : ch07Character (2 ^ (b + 3)) χ :=
      character_of_kernel_trivial (p := 2) (a := b + 2) (by norm_num)
        (by simpa [show 4 + b = b + 4 by omega] using hχ.1)
        (by simpa [show (b + 2) + 1 = b + 3 by omega] using htriv)
    exact hχ.2.2 (2 ^ (b + 3)) (pow_dvd_pow 2 (by omega)) (pow_pos (by norm_num) _)
      (pow_lt_pow_right₀ (by norm_num) (by omega)) ⟨χ, hchar, fun n _ => rfl⟩

/-- The primitive real character mod an odd prime is the Legendre symbol. -/
theorem prime_eq_legendre {p : ℕ} [Fact p.Prime] {χ : ℕ → ℝ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hχ : ch07Primitive p χ) :
    ∀ n, χ n = (legendreSym p (n : ℤ) : ℝ) := by
  -- A square mod `p` (away from `p`) has `χ`-value `1`.
  have hsq_one : ∀ m : ℕ, ¬ p ∣ m → IsSquare (m : ZMod p) → χ m = 1 := by
    intro m hpm hsq
    obtain ⟨y, hy⟩ := hsq
    have hmod : m ≡ y.val * y.val [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hy]
    have hndvd : ¬ p ∣ y.val := by
      intro h
      apply hpm
      have h1 : (y.val * y.val) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
      have h2 : m % p = 0 := by rw [hmod, h1]
      exact Nat.dvd_of_mod_eq_zero h2
    have hcop : Nat.gcd y.val p = 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact hndvd
    have hval := unit_val hχ.1 y.val hcop
    have hχm : χ m = χ (y.val * y.val) := periodic_eq_of_modEq hχ.1.2.2.1 hmod
    rw [hχm, hχ.1.2.2.2.1]
    rcases hval with h | h <;> rw [h] <;> norm_num
  intro n
  by_cases hpn : p ∣ n
  · have hχ0 : χ n = 0 := by
      rw [hχ.1.2.2.2.2.1]
      intro hg
      have : p ∣ 1 := by
        rw [← hg]
        exact Nat.dvd_gcd hpn (dvd_refl p)
      exact hp.ne_one (Nat.dvd_one.mp this)
    have hls : legendreSym p (n : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff n p).mpr hpn
    rw [hχ0, hls]
    norm_num
  · by_cases hsq : IsSquare (n : ZMod p)
    · have hχ1 : χ n = 1 := hsq_one n hpn hsq
      have hne : (n : ZMod p) ≠ 0 := by
        intro h
        exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
      have hls : legendreSym p (n : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff' p hne]
        exact hsq
      rw [hχ1, hls]
      norm_num
    · obtain ⟨n₀, hgn₀, hn₀⟩ := hχ.2.1
      have hpn₀ : ¬ p ∣ n₀ := by
        intro h
        have : p ∣ 1 := by
          rw [← hgn₀]
          exact Nat.dvd_gcd h (dvd_refl p)
        exact hp.ne_one (Nat.dvd_one.mp this)
      have hn₀_nonsq : ¬ IsSquare (n₀ : ZMod p) := by
        intro h
        have h1 : χ n₀ = 1 := hsq_one n₀ hpn₀ h
        rw [hn₀] at h1
        norm_num at h1
      have hl1 : legendreSym p (n : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff']
        exact hsq
      have hl2 : legendreSym p (n₀ : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff']
        exact hn₀_nonsq
      have hne : (((n * n₀ : ℕ) : ZMod p)) ≠ 0 := by
        intro h
        have hdvd : p ∣ n * n₀ := (ZMod.natCast_eq_zero_iff (n * n₀) p).mp h
        rcases hp.dvd_mul.mp hdvd with h' | h'
        · exact hpn h'
        · exact hpn₀ h'
      have hmul : legendreSym p ((n * n₀ : ℕ) : ℤ) = 1 := by
        rw [Int.natCast_mul, legendreSym.mul, hl1, hl2]
        norm_num
      have hsq_mul : IsSquare (((n * n₀ : ℕ) : ZMod p)) := by
        rw [← legendreSym.eq_one_iff' p hne]
        exact hmul
      have hpm : ¬ p ∣ n * n₀ := by
        intro h
        rcases hp.dvd_mul.mp h with h' | h'
        · exact hpn h'
        · exact hpn₀ h'
      have hχmul : χ (n * n₀) = 1 := hsq_one (n * n₀) hpm hsq_mul
      have hfac : χ (n * n₀) = χ n * χ n₀ := hχ.1.2.2.2.1 n n₀
      rw [hfac, hn₀] at hχmul
      have hn_neg : χ n = -1 := by linarith
      rw [hn_neg, hl1]
      norm_num

/-- The primitive real character mod 4 is `χ₄`. -/
theorem four_eq_chi4 {χ : ℕ → ℝ} (hχ : ch07Primitive 4 χ) :
    ∀ n, χ n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := by
  have h0 : χ 0 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  have h2 : χ 2 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  have h3 : χ 3 = -1 := by
    have h3n0 : χ 3 ≠ 0 := by
      intro h
      exact (hχ.1.2.2.2.2.1 3).mp h (by norm_num)
    rcases hχ.1.2.2.2.2.2 3 with h | h | h
    · exact h
    · exact absurd h h3n0
    · exfalso
      obtain ⟨n, hgn, hn⟩ := hχ.2.1
      have hodd : n % 2 = 1 := by
        have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hne : n % 2 ≠ 0 := by
          intro h0
          have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
          have : 2 ∣ Nat.gcd n 4 := Nat.dvd_gcd h2dvd (by norm_num : 2 ∣ 4)
          rw [hgn] at this
          omega
        omega
      have hcases : n % 4 = 1 ∨ n % 4 = 3 := by omega
      have h1 : χ n = χ (n % 4) := periodic_eq_mod hχ.1.2.2.1 n
      rcases hcases with h4 | h4
      · rw [h1, h4, hχ.1.2.1] at hn
        norm_num at hn
      · rw [h1, h4, h] at hn
        norm_num at hn
  intro n
  have hn : χ n = χ (n % 4) := periodic_eq_mod hχ.1.2.2.1 n
  rw [hn, ZMod.χ₄_nat_mod_four]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have := Nat.mod_lt n (by norm_num : 0 < 4)
    omega
  rcases hcases with h | h | h | h
  · rw [h, h0, show ZMod.χ₄ ((0 : ℕ) : ZMod 4) = 0 by rfl]
    norm_num
  · rw [h, hχ.1.2.1, show ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 by rfl]
    norm_num
  · rw [h, h2, show ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 by rfl]
    norm_num
  · rw [h, h3, show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by rfl]
    norm_num

/-- The primitive real characters mod 8 are `χ₈` and `χ₈'`. -/
theorem eight_cases {χ : ℕ → ℝ} (hχ : ch07Primitive 8 χ) :
    (∀ n, χ n = ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℝ)) ∨
    (∀ n, χ n = ((ZMod.χ₈' (n : ZMod 8) : ℤ) : ℝ)) := by
  have h5 : χ 5 = -1 := by
    rcases unit_val hχ.1 5 (by norm_num) with h | h
    · exfalso
      have hchar4 : ch07Character 4 χ := by
        refine ⟨by norm_num, hχ.1.2.1, ?_, hχ.1.2.2.2.1, ?_, hχ.1.2.2.2.2.2⟩
        · intro n
          by_cases hn2 : 2 ∣ n
          · have hn0 : χ n = 0 := by
              rw [hχ.1.2.2.2.2.1]
              intro hg
              have : 2 ∣ Nat.gcd n 8 := Nat.dvd_gcd hn2 (by norm_num : 2 ∣ 8)
              rw [hg] at this
              omega
            have hn40 : χ (n + 4) = 0 := by
              rw [hχ.1.2.2.2.2.1]
              intro hg
              have hn4 : 2 ∣ n + 4 := Nat.dvd_add hn2 (by norm_num : 2 ∣ 4)
              have : 2 ∣ Nat.gcd (n + 4) 8 := Nat.dvd_gcd hn4 (by norm_num : 2 ∣ 8)
              rw [hg] at this
              omega
            rw [hn0, hn40]
          · have hodd : n % 2 = 1 := by
              have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
              have hne : n % 2 ≠ 0 := by
                intro h0
                exact hn2 (Nat.dvd_of_mod_eq_zero h0)
              omega
            have hmod : n + 4 ≡ 5 * n [MOD 8] := by
              rw [Nat.ModEq]
              omega
            rw [periodic_eq_of_modEq hχ.1.2.2.1 hmod, hχ.1.2.2.2.1, h, one_mul]
        · intro n
          rw [hχ.1.2.2.2.2.1]
          have hcop : Nat.Coprime n 8 ↔ Nat.Coprime n 4 := by
            rw [show (8:ℕ) = 2^3 by norm_num, show (4:ℕ) = 2^2 by norm_num,
                Nat.coprime_pow_right_iff (by norm_num : 0 < 3),
                Nat.coprime_pow_right_iff (by norm_num : 0 < 2)]
          have h1 : Nat.gcd n 8 = 1 ↔ Nat.Coprime n 8 := (Nat.coprime_iff_gcd_eq_one).symm
          have h2 : Nat.gcd n 4 = 1 ↔ Nat.Coprime n 4 := (Nat.coprime_iff_gcd_eq_one).symm
          exact not_iff_not.mpr (h1.trans (hcop.trans h2.symm))
      exact hχ.2.2 4 (by norm_num) (by norm_num) (by norm_num) ⟨χ, hchar4, fun n _ => rfl⟩
    · exact h
  have h3 : χ 3 = 1 ∨ χ 3 = -1 := unit_val hχ.1 3 (by norm_num)
  have h7 : χ 7 = -χ 3 := by
    have hmod : 7 ≡ 3 * 5 [MOD 8] := by rw [Nat.ModEq]
    have h1 := periodic_eq_of_modEq hχ.1.2.2.1 hmod
    rw [hχ.1.2.2.2.1, h5] at h1
    linarith
  have h0 : χ 0 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  have h2 : χ 2 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  have h4 : χ 4 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  have h6 : χ 6 = 0 := by
    rw [hχ.1.2.2.2.2.1]
    norm_num
  rcases h3 with h3 | h3
  · right
    intro n
    have hn : χ n = χ (n % 8) := periodic_eq_mod hχ.1.2.2.1 n
    rw [hn, ← ZMod.natCast_mod n 8]
    have hcases : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
      have := Nat.mod_lt n (by norm_num : 0 < 8)
      omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [h, h0, show ZMod.χ₈' ((0 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, hχ.1.2.1, show ZMod.χ₈' ((1 : ℕ) : ZMod 8) = 1 by rfl]; norm_num
    · rw [h, h2, show ZMod.χ₈' ((2 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, h3, show ZMod.χ₈' ((3 : ℕ) : ZMod 8) = 1 by rfl]; norm_num
    · rw [h, h4, show ZMod.χ₈' ((4 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, h5, show ZMod.χ₈' ((5 : ℕ) : ZMod 8) = -1 by rfl]; norm_num
    · rw [h, h6, show ZMod.χ₈' ((6 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, show χ 7 = -1 by linarith [h7, h3],
          show ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1 by rfl]; norm_num
  · left
    intro n
    have hn : χ n = χ (n % 8) := periodic_eq_mod hχ.1.2.2.1 n
    rw [hn, ZMod.χ₈_nat_mod_eight]
    have hcases : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
      have := Nat.mod_lt n (by norm_num : 0 < 8)
      omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [h, h0, show ZMod.χ₈ ((0 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, hχ.1.2.1, show ZMod.χ₈ ((1 : ℕ) : ZMod 8) = 1 by rfl]; norm_num
    · rw [h, h2, show ZMod.χ₈ ((2 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, h3, show ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 by rfl]; norm_num
    · rw [h, h4, show ZMod.χ₈ ((4 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, h5, show ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 by rfl]; norm_num
    · rw [h, h6, show ZMod.χ₈ ((6 : ℕ) : ZMod 8) = 0 by rfl]; norm_num
    · rw [h, show χ 7 = 1 by linarith [h7, h3],
          show ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 by rfl]; norm_num

/-- Q1: the Gauss sum of `χ₄` mod 4 equals `2 * I`. -/
theorem gauss_four {χ : ℕ → ℝ}
    (hχ : ∀ n, χ n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)) :
    ch07Gauss 4 χ = 2 * Complex.I := by
  have h1 : χ 1 = 1 := by rw [hχ]; norm_num
  have h2 : χ 2 = 0 := by rw [hχ]; norm_num
  have h3 : χ 3 = -1 := by rw [hχ]; norm_num
  have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = Complex.I := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)
        = ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 + 1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = -1 := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 + 1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)
        = (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_mul_I]
  have e3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 + 1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ))
      = -Complex.I := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((2 + 1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)
        = ((3 : ℕ) : ℂ) * (((Real.pi : ℂ) / 2) * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [pow_three, Complex.I_mul_I]
    ring
  have hsum : (∑ r ∈ Finset.Icc 1 (4 - 1),
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((4 : ℕ) : ℂ)))
      = 2 * Complex.I := by
    change (∑ r ∈ Finset.Icc 1 3,
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((4 : ℕ) : ℂ)))
      = 2 * Complex.I
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [h1, h2, h3]
    rw [e1, e2, e3]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    ring
  rw [ch07Gauss]
  exact hsum

/-- Q2 (first case): the Gauss sum of `χ₈` mod 8 equals `2 * √2`. -/
theorem gauss_eight {χ : ℕ → ℝ}
    (hχ : ∀ n, χ n = ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℝ)) :
    ch07Gauss 8 χ = 2 * (Real.sqrt 2 : ℂ) := by
  have h1 : χ 1 = 1 := by rw [hχ]; norm_num
  have h2 : χ 2 = 0 := by rw [hχ]; norm_num
  have h3 : χ 3 = -1 := by rw [hχ]; norm_num
  have h4 : χ 4 = 0 := by rw [hχ]; norm_num
  have h5 : χ 5 = -1 := by rw [hχ]; norm_num
  have h6 : χ 6 = 0 := by rw [hχ]; norm_num
  have h7 : χ 7 = 1 := by rw [hχ]; norm_num
  set z : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) with hz
  have hz1 : z = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hz, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hz2 : z ^ 2 = Complex.I := by
    rw [hz, ← Complex.exp_nat_mul]
    have h : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
        = ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have h3pow : z ^ 3 = Complex.I * z := by rw [pow_succ, hz2]
  have h4pow : z ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hz2, Complex.I_mul_I]
  have h5pow : z ^ 5 = -z := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, h4pow, pow_one]
    ring
  have h7pow : z ^ 7 = -Complex.I * z := by
    rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add, h4pow, h3pow]
    ring
  have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) = z := by
    rw [hz]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 2 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 3 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e4 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 4 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e5 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 5 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e6 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((5 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 6 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e7 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((6 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 7 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : (∑ r ∈ Finset.Icc 1 (8 - 1),
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((8 : ℕ) : ℂ)))
      = z - z ^ 3 - z ^ 5 + z ^ 7 := by
    change (∑ r ∈ Finset.Icc 1 7,
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((8 : ℕ) : ℂ)))
      = z - z ^ 3 - z ^ 5 + z ^ 7
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 6 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [h1, h2, h3, h4, h5, h6, h7]
    rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    ring
  have hzprod : z * (1 - Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [hz1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hgoal : z - Complex.I * z - -z + -Complex.I * z = 2 * (Real.sqrt 2 : ℂ) := by
    calc
      z - Complex.I * z - -z + -Complex.I * z = 2 * (z * (1 - Complex.I)) := by ring
      _ = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hzprod]
  rw [ch07Gauss]
  rw [hsum]
  rw [h3pow, h5pow, h7pow]
  exact hgoal

/-- Q2 (second case): the Gauss sum of `χ₈'` mod 8 equals `2 * √2 * I`. -/
theorem gauss_eight' {χ : ℕ → ℝ}
    (hχ : ∀ n, χ n = ((ZMod.χ₈' (n : ZMod 8) : ℤ) : ℝ)) :
    ch07Gauss 8 χ = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by
  have h1 : χ 1 = 1 := by rw [hχ]; norm_num
  have h2 : χ 2 = 0 := by rw [hχ]; norm_num
  have h3 : χ 3 = 1 := by rw [hχ]; norm_num
  have h4 : χ 4 = 0 := by rw [hχ]; norm_num
  have h5 : χ 5 = -1 := by rw [hχ]; norm_num
  have h6 : χ 6 = 0 := by rw [hχ]; norm_num
  have h7 : χ 7 = -1 := by rw [hχ]; norm_num
  set z : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) with hz
  have hz1 : z = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hz, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hz2 : z ^ 2 = Complex.I := by
    rw [hz, ← Complex.exp_nat_mul]
    have h : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
        = ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have h3pow : z ^ 3 = Complex.I * z := by rw [pow_succ, hz2]
  have h4pow : z ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hz2, Complex.I_mul_I]
  have h5pow : z ^ 5 = -z := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, h4pow, pow_one]
    ring
  have h7pow : z ^ 7 = -Complex.I * z := by
    rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add, h4pow, h3pow]
    ring
  have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) = z := by
    rw [hz]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 2 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 3 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e4 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 4 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e5 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 5 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e6 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((5 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 6 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e7 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((6 + 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ))
      = z ^ 7 := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : (∑ r ∈ Finset.Icc 1 (8 - 1),
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((8 : ℕ) : ℂ)))
      = z + z ^ 3 - z ^ 5 - z ^ 7 := by
    change (∑ r ∈ Finset.Icc 1 7,
      (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((8 : ℕ) : ℂ)))
      = z + z ^ 3 - z ^ 5 - z ^ 7
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 6 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [h1, h2, h3, h4, h5, h6, h7]
    rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    ring
  have hzprod : z * (1 + Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [hz1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hgoal : z + Complex.I * z - -z - -Complex.I * z = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by
    calc
      z + Complex.I * z - -z - -Complex.I * z = 2 * (z * (1 + Complex.I)) := by ring
      _ = 2 * (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) := by rw [hzprod]
      _ = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by ring
  rw [ch07Gauss]
  rw [hsum]
  rw [h3pow, h5pow, h7pow]
  exact hgoal

/-- Q3: the Gauss sum of a primitive real character mod an odd prime is
`(if p % 4 = 1 then 1 else I) * √p`. -/
theorem gauss_prime {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2)
    {χ : ℕ → ℝ} (hχ : ch07Primitive p χ)
    (hval : ∀ n, χ n = (legendreSym p n : ℝ)) :
    ch07Gauss p χ = (if p % 4 = 1 then 1 else Complex.I) * (Real.sqrt p : ℂ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    omega
  have hchar : ch07ToDirichlet hp3 hχ.1
      = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := by
    apply MulChar.ext'
    intro a
    rw [ch07ToDirichlet_apply_val hp3 hχ.1 a, hval a.val, MulChar.ringHomComp_apply,
      legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp
  rw [← gaussSum_ch07ToDirichlet hp3 hχ.1, hchar]
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  · rcases Nat.odd_mod_four_iff.mp hodd with h1 | h3
    · rw [if_pos h1, gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one h1]
      ring
    · rw [if_neg (by omega), gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three h3]

/-- Sign step for the CRT combination of a prime and an odd coprime factor: the Jacobi
reciprocity sign times the two local signs is the sign of the product. -/
private lemma jacobi_sign_step {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm0 : m ≠ 0)
    (hcop : p.Coprime m) (hmo : Odd m) :
    ((jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m : ℤ) : ℂ) *
      ((if p % 4 = 1 then (1 : ℂ) else Complex.I) * (Real.sqrt p : ℂ)) *
      ((if m % 4 = 1 then (1 : ℂ) else Complex.I) * (Real.sqrt m : ℂ))
    = (if (p * m) % 4 = 1 then (1 : ℂ) else Complex.I) * (Real.sqrt ((p * m : ℕ) : ℝ) : ℂ) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hpo2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hmo2 : m % 2 = 1 := Nat.odd_iff.mp hmo
  have hgcd : Int.gcd (p : ℤ) (m : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs]
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_iff_gcd_eq_one.mp hcop
  have hgcd' : Int.gcd (m : ℤ) (p : ℤ) = 1 := by
    rw [Int.gcd_comm]
    exact hgcd
  rcases Nat.odd_mod_four_iff.mp hpo2 with hp1 | hp3
  · rcases Nat.odd_mod_four_iff.mp hmo2 with hm1 | hm3
    · -- p ≡ 1, m ≡ 1
      have hJ : jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hm1 (Nat.odd_iff.mpr hpo2)]
        rw [← pow_two, jacobiSym.sq_one hgcd]
      have hmod : (p * m) % 4 = 1 := by norm_num [Nat.mul_mod, hp1, hm1]
      rw [hJ, hp1, hm1, hmod]
      simp only [if_true, if_false, reduceIte]
      push_cast
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ p)]
      push_cast
      ring
    · -- p ≡ 1, m ≡ 3
      have hJ : jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hmo2) hp1]
        rw [← pow_two, jacobiSym.sq_one hgcd]
      have hmod : (p * m) % 4 = 3 := by norm_num [Nat.mul_mod, hp1, hm3]
      rw [hJ, hp1, hm3, hmod]
      norm_num
      ring
  · rcases Nat.odd_mod_four_iff.mp hmo2 with hm1 | hm3
    · -- p ≡ 3, m ≡ 1
      have hJ : jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hm1 hpodd]
        rw [← pow_two, jacobiSym.sq_one hgcd]
      have hmod : (p * m) % 4 = 3 := by norm_num [Nat.mul_mod, hp3, hm1]
      rw [hJ, hp3, hm1, hmod]
      norm_num
      ring
    · -- p ≡ 3, m ≡ 3
      have hJ : jacobiSym (m : ℤ) p * jacobiSym (p : ℤ) m = -1 := by
        rw [jacobiSym.quadratic_reciprocity_three_mod_four hp3 hm3]
        rw [mul_neg, ← pow_two, jacobiSym.sq_one hgcd']
      have hmod : (p * m) % 4 = 1 := by norm_num [Nat.mul_mod, hp3, hm3]
      rw [hJ, hp3, hm3, hmod]
      norm_num
      ring_nf
      rw [Complex.I_sq]
      ring

/-- O1: for odd `m ≥ 3` and primitive real `χ mod m`, `χ` is the Jacobi symbol and
`G_χ = (if m % 4 = 1 then 1 else I) * √m`. -/
theorem odd_classification : ∀ m : ℕ, Odd m → 3 ≤ m → ∀ χ : ℕ → ℝ, ch07Primitive m χ →
    (∀ n : ℕ, χ n = (jacobiSym n m : ℝ)) ∧
    ch07Gauss m χ = (if m % 4 = 1 then 1 else Complex.I) * (Real.sqrt m : ℂ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmodd hm3 χ hχ
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    let p := m.minFac
    have hp : p.Prime := by
      dsimp only [p]
      exact Nat.minFac_prime hm1
    have hpdvd : p ∣ m := by
      dsimp only [p]
      exact Nat.minFac_dvd m
    haveI : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      intro hp2eq
      have h2dvd : 2 ∣ m := hp2eq ▸ hpdvd
      exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h2dvd)
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    obtain ⟨a, m', hpm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
    have ha1 : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hm
      exact hpm' (hm ▸ hpdvd)
    have hmodd' : Odd m' := Odd.of_dvd_nat hmodd ⟨p ^ a, by rw [hm]; ring⟩
    have huv : (p ^ a).Coprime m' := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < a)]
      exact (hp.coprime_iff_not_dvd).2 hpm'
    by_cases hm'1 : m' = 1
    · subst m'
      simp only [mul_one] at hm
      have hpa : a = 1 := odd_prime_power_exp_one hp hp2 ha1 (hm ▸ hχ)
      have hχp : ch07Primitive p χ := by
        have h := hm ▸ hχ
        rwa [hpa, pow_one] at h
      have hmp : m = p := by rw [hm, hpa, pow_one]
      have hval : ∀ n, χ n = (legendreSym p n : ℝ) := prime_eq_legendre hp hp2 hχp
      refine ⟨?_, ?_⟩
      · intro n
        rw [hval n, jacobiSym.legendreSym.to_jacobiSym p (n : ℤ), hmp]
      · have hg := gauss_prime hp hp2 hχp hval
        rw [hmp]
        exact hg
    · have hm'0 : m' ≠ 0 := by
        rcases hmodd' with ⟨k, hk⟩
        omega
      have hm'3 : 3 ≤ m' := by
        rcases hmodd' with ⟨k, hk⟩
        omega
      have hm'lt : m' < m := by
        rw [hm]
        have hpa3 : 3 ≤ p ^ a := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) ha1
            _ ≤ p ^ a := Nat.pow_le_pow_left hp3 a
        nlinarith
      have hpa1 : 1 < p ^ a := by
        have hle : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.one_lt.le ha1
        exact lt_of_lt_of_le hp.one_lt (by simpa using hle)
      let χu : ℕ → ℝ := crtPart (p ^ a) m' huv χ
      let χv : ℕ → ℝ := crtPart m' (p ^ a) huv.symm χ
      have hcu : ch07Character (p ^ a) χu := crtPart_character (by positivity) huv (hm ▸ hχ.1)
      have hcv : ch07Character m' χv := crtPart_character' (by omega) huv (hm ▸ hχ.1)
      have hpu : ch07Primitive (p ^ a) χu :=
        crtPart_primitive hpa1 (by omega) huv (hm ▸ hχ)
      have hpv : ch07Primitive m' χv :=
        crtPart_primitive' hpa1 (by omega) huv (hm ▸ hχ)
      have hpa : a = 1 := odd_prime_power_exp_one hp hp2 ha1 hpu
      obtain ⟨ihval, ihgauss⟩ := ih m' hm'lt hmodd' hm'3 χv hpv
      have hfac : ∀ n, χ n = χu n * χv n := crtPart_mul (hm ▸ hχ.1) huv
      have hvalu : ∀ n, χu n = (legendreSym p n : ℝ) := by
        have hχp : ch07Primitive p χu := by
          have h := hpu
          rwa [hpa, pow_one] at h
        exact prime_eq_legendre hp hp2 hχp
      refine ⟨?_, ?_⟩
      · -- values: χ = J(·|m)
        intro n
        haveI : NeZero p := ⟨hp.ne_zero⟩
        haveI : NeZero m' := ⟨hm'0⟩
        rw [hfac n, hvalu n, ihval n]
        push_cast
        rw [jacobiSym.legendreSym.to_jacobiSym p (n : ℤ)]
        push_cast
        rw [← Int.cast_mul, ← jacobiSym.mul_right (n : ℤ) p m']
        rw [hpa, pow_one] at hm
        rw [hm]
      · -- Gauss sum
        have hcu' : ch07Character p χu := by
          have h := hcu
          rwa [hpa, pow_one] at h
        have hχp : ch07Primitive p χu := by
          have h := hpu
          rwa [hpa, pow_one] at h
        have hc' : ch07Character (p * m') χ := by
          have h := hm ▸ hχ.1
          rwa [hpa, pow_one] at h
        have hcop : p.Coprime m' := by
          have h := huv
          rwa [hpa, pow_one] at h
        have hg := GaussCRT.crt_gauss p m' hp3 hm'3 hcop χ χu χv hc' hcu' hcv hfac
        have hg1 := gauss_prime hp hp2 hχp hvalu
        rw [hg1, ihgauss, hvalu m', ihval p] at hg
        push_cast at hg
        rw [jacobiSym.legendreSym.to_jacobiSym p (m' : ℤ)] at hg
        push_cast at hg
        rw [hpa, pow_one] at hm
        rw [hm]
        rw [hg]
        rw [← Int.cast_mul]
        exact jacobi_sign_step hp hp2 hm'0 hcop hmodd'

/-- F1: the Gauss sum of an odd real primitive character `χ mod k` with
`χ (k-1) = -1` is `I * √k`. -/
theorem gauss_sign (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k) (hχ : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ch07Gauss k χ = Complex.I * (Real.sqrt k : ℂ) := by
  obtain ⟨a, m, hmodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  by_cases hm1 : m = 1
  · subst m
    simp only [mul_one] at *
    have ha : a = 2 ∨ a = 3 := two_power_exp hχ
    rcases ha with rfl | rfl
    · norm_num at *
      have hval := four_eq_chi4 hχ
      have hg := gauss_four hval
      rw [hg]
      ring
    · norm_num at *
      rcases eight_cases hχ with h8 | h8'
      · have h7 := hodd
        rw [h8 7] at h7
        norm_num at h7
      · have hg := gauss_eight' h8'
        have h8eq : (Real.sqrt 8 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
          rw [show (8:ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
        rw [hg, h8eq]
        ring
  · by_cases ha0 : a = 0
    · subst a
      simp only [pow_zero, one_mul] at *
      obtain ⟨hval, hg⟩ := odd_classification m hmodd hk χ hχ
      rw [hg]
      have hJ : jacobiSym ((m - 1 : ℕ) : ℤ) m = -1 := by
        have h := hval (m - 1)
        rw [hodd] at h
        exact_mod_cast h.symm
      have hJ2 : jacobiSym (-1 : ℤ) m = -1 := by
        have hJeq : jacobiSym ((m - 1 : ℕ) : ℤ) m = jacobiSym (-1 : ℤ) m := by
          apply jacobiSym.mod_left'
          have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]
            simp
          have hm1 : ((m - 1 : ℕ) : ℤ) % m = (m - 1 : ℤ) := by
            rw [hcast]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          have hm2 : (-1 : ℤ) % m = (m - 1 : ℤ) := by
            rw [show (-1 : ℤ) = (m - 1 : ℤ) + (-1 : ℤ) * (m : ℤ) by ring]
            rw [Int.add_mul_emod_self_right]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          exact hm1.trans hm2.symm
        exact hJeq.symm.trans hJ
      have hchi4 : ZMod.χ₄ (m : ZMod 4) = -1 := by
        rw [← jacobiSym.at_neg_one hmodd]
        exact hJ2
      have hm4 : m % 4 = 3 := by
        have h := ZMod.χ₄_nat_eq_if_mod_four m
        rw [hchi4] at h
        have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmodd
        rw [hm2] at h
        norm_num at h
        rcases Nat.odd_mod_four_iff.mp hm2 with h1 | h3
        · rw [h1] at h
          norm_num at h
        · exact h3
      rw [if_neg (by omega : m % 4 ≠ 1)]
    · -- a ≥ 1 and m ≥ 3
      have ha1 : 1 ≤ a := by omega
      have hm3 : 3 ≤ m := by
        rcases hmodd with ⟨t, ht⟩
        omega
      have hpa1 : 1 < 2 ^ a := by
        have hle : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha1
        exact lt_of_lt_of_le (by norm_num : 1 < 2) (by simpa using hle)
      have huv : (2 ^ a).Coprime m := (Nat.coprime_two_left.mpr hmodd).pow_left a
      let χu : ℕ → ℝ := crtPart (2 ^ a) m huv χ
      let χv : ℕ → ℝ := crtPart m (2 ^ a) huv.symm χ
      have hcu : ch07Character (2 ^ a) χu := crtPart_character (by positivity) huv hχ.1
      have hcv : ch07Character m χv := crtPart_character' (by omega) huv hχ.1
      have hpu : ch07Primitive (2 ^ a) χu :=
        crtPart_primitive hpa1 (by omega) huv hχ
      have hpv : ch07Primitive m χv :=
        crtPart_primitive' hpa1 (by omega) huv hχ
      have ha : a = 2 ∨ a = 3 := two_power_exp hpu
      obtain ⟨ihval, ihgauss⟩ := odd_classification m hmodd hm3 χv hpv
      have hfac : ∀ n, χ n = χu n * χv n := by
        intro n
        simpa [χu, χv] using crtPart_mul hχ.1 huv n
      have hneg_u : χu (2 ^ a * m - 1) = χu (2 ^ a - 1) := by
        simpa [χu] using crtPart_neg_one (u := 2 ^ a) (v := m) (by positivity) (by omega) huv hχ.1
      have hneg_v : χv (2 ^ a * m - 1) = χv (m - 1) := by
        have h' : χv (m * 2 ^ a - 1) = χv (m - 1) := by
          simpa [χv] using crtPart_neg_one (u := m) (v := 2 ^ a) (by omega) (by positivity)
            huv.symm (by simpa [mul_comm] using hχ.1)
        rwa [show 2 ^ a * m - 1 = m * 2 ^ a - 1 by rw [Nat.mul_comm (2 ^ a) m]]
      have hpar : χu (2 ^ a - 1) * χv (m - 1) = -1 := by
        have h1 := hfac (2 ^ a * m - 1)
        rw [hodd] at h1
        rw [hneg_u, hneg_v] at h1
        exact h1.symm
      have hvm : χv (m - 1) = ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) := by
        rw [ihval (m - 1)]
        have hJ : jacobiSym ((m - 1 : ℕ) : ℤ) m = jacobiSym (-1 : ℤ) m := by
          have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]
            simp
          have hm1 : ((m - 1 : ℕ) : ℤ) % m = (m - 1 : ℤ) := by
            rw [hcast]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          have hm2 : (-1 : ℤ) % m = (m - 1 : ℤ) := by
            rw [show (-1 : ℤ) = (m - 1 : ℤ) + (-1 : ℤ) * (m : ℤ) by ring]
            rw [Int.add_mul_emod_self_right]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          exact jacobiSym.mod_left' (hm1.trans hm2.symm)
        rw [hJ, jacobiSym.at_neg_one hmodd]
      have hgcd2 : Int.gcd (2 : ℤ) (m : ℤ) = 1 := by
        rw [Int.gcd_eq_natAbs]
        simp only [Int.natAbs_natCast]
        exact Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_two_left.mpr hmodd)
      have hchi8sq : ZMod.χ₈ (m : ZMod 8) ^ 2 = 1 := by
        have h := jacobiSym.sq_one (a := (2 : ℤ)) (b := m) hgcd2
        rwa [jacobiSym.at_two hmodd] at h
      have hchi8four : ZMod.χ₈ (m : ZMod 8) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hchi8sq]
        norm_num
      have hJ4 : jacobiSym ((2 ^ 2 : ℕ) : ℤ) m = 1 := by
        rw [show ((2 ^ 2 : ℕ) : ℤ) = (2 : ℤ) ^ 2 by norm_num, jacobiSym.pow_left]
        exact jacobiSym.sq_one hgcd2
      have hJ8 : jacobiSym ((2 ^ 3 : ℕ) : ℤ) m = ZMod.χ₈ (m : ZMod 8) ^ 3 := by
        rw [show ((2 ^ 3 : ℕ) : ℤ) = (2 : ℤ) ^ 3 by norm_num, jacobiSym.pow_left,
          jacobiSym.at_two hmodd]
      have hm4_of_chi4 : ∀ c : ℤ, ZMod.χ₄ (m : ZMod 4) = c →
          (c = 1 ∧ m % 4 = 1) ∨ (c = -1 ∧ m % 4 = 3) := by
        intro c hc
        have h := ZMod.χ₄_nat_eq_if_mod_four m
        rw [hc] at h
        have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmodd
        rw [hm2] at h
        rcases Nat.odd_mod_four_iff.mp hm2 with h1 | h3
        · left
          rw [h1] at h
          exact ⟨by simpa using h, h1⟩
        · right
          rw [h3] at h
          exact ⟨by simpa using h, h3⟩
      have hsqrt4 : (Real.sqrt ((4 * m : ℕ) : ℝ) : ℂ) = 2 * (Real.sqrt (m : ℝ) : ℂ) := by
        rw [show ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) by push_cast; ring]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hsqrt8 : (Real.sqrt ((8 * m : ℕ) : ℝ) : ℂ)
          = 2 * (Real.sqrt 2 : ℂ) * (Real.sqrt (m : ℝ) : ℂ) := by
        rw [show ((8 * m : ℕ) : ℝ) = 4 * (2 * (m : ℝ)) by push_cast; ring]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
      rcases ha with rfl | rfl
      · -- a = 2, χu = χ₄
        have hval_u : ∀ n, χu n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := four_eq_chi4 hpu
        have hu3 : χu (2 ^ 2 - 1) = -1 := by
          norm_num
          rw [hval_u]
          norm_num
        have hvm1 : χv (m - 1) = 1 := by
          have h := hpar
          rw [hu3] at h
          linarith
        have hchi4m : ZMod.χ₄ (m : ZMod 4) = 1 := by
          have h := hvm
          rw [hvm1] at h
          exact_mod_cast h.symm
        have hm4 : m % 4 = 1 := by
          rcases hm4_of_chi4 1 hchi4m with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · norm_num at h
        have hum : χu m = 1 := by
          rw [hval_u m, hchi4m]
          norm_num
        have hvm2 : χv (2 ^ 2) = 1 := by
          rw [ihval (2 ^ 2), hJ4]
          norm_num
        have hg1 : ch07Gauss (2 ^ 2) χu = 2 * Complex.I := gauss_four hval_u
        have hg := GaussCRT.crt_gauss (2 ^ 2) m (by norm_num) hm3 huv χ χu χv hχ.1 hcu hcv hfac
        rw [hg1, ihgauss, hvm2, hum, hm4] at hg
        norm_num at hg
        rw [show (2 ^ 2 : ℕ) * m = 4 * m by norm_num]
        rw [hg, hsqrt4]
        ring
      · -- a = 3
        rcases eight_cases hpu with h8 | h8'
        · -- χu = χ₈
          have hu7 : χu (2 ^ 3 - 1) = 1 := by
            norm_num
            rw [h8]
            norm_num
          have hvm1 : χv (m - 1) = -1 := by
            have h := hpar
            rw [hu7] at h
            linarith
          have hchi4m : ZMod.χ₄ (m : ZMod 4) = -1 := by
            have h := hvm
            rw [hvm1] at h
            exact_mod_cast h.symm
          have hm4 : m % 4 = 3 := by
            rcases hm4_of_chi4 (-1) hchi4m with ⟨h, -⟩ | ⟨-, h⟩
            · norm_num at h
            · exact h
          have hum : χu m = ((ZMod.χ₈ (m : ZMod 8) : ℤ) : ℝ) := h8 m
          have hvm8 : χv (2 ^ 3) = ((ZMod.χ₈ (m : ZMod 8) ^ 3 : ℤ) : ℝ) := by
            rw [ihval (2 ^ 3), hJ8]
          have hcross : χu m * χv (2 ^ 3) = 1 := by
            rw [hum, hvm8, ← Int.cast_mul]
            rw [show ZMod.χ₈ (m : ZMod 8) * ZMod.χ₈ (m : ZMod 8) ^ 3
                = ZMod.χ₈ (m : ZMod 8) ^ 4 by ring]
            rw [hchi8four]
            norm_num
          have hg1 : ch07Gauss (2 ^ 3) χu = 2 * (Real.sqrt 2 : ℂ) := gauss_eight h8
          have hg := GaussCRT.crt_gauss (2 ^ 3) m (by norm_num) hm3 huv χ χu χv hχ.1 hcu hcv hfac
          rw [hg1, ihgauss, hcross, hm4] at hg
          norm_num at hg
          rw [show (2 ^ 3 : ℕ) * m = 8 * m by norm_num]
          rw [hg, hsqrt8]
          ring
        · -- χu = χ₈'
          have hu7 : χu (2 ^ 3 - 1) = -1 := by
            norm_num
            rw [h8']
            norm_num
          have hvm1 : χv (m - 1) = 1 := by
            have h := hpar
            rw [hu7] at h
            linarith
          have hchi4m : ZMod.χ₄ (m : ZMod 4) = 1 := by
            have h := hvm
            rw [hvm1] at h
            exact_mod_cast h.symm
          have hm4 : m % 4 = 1 := by
            rcases hm4_of_chi4 1 hchi4m with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · norm_num at h
          have hum : χu m = ((ZMod.χ₈' (m : ZMod 8) : ℤ) : ℝ) := h8' m
          have hvm8 : χv (2 ^ 3) = ((ZMod.χ₈ (m : ZMod 8) ^ 3 : ℤ) : ℝ) := by
            rw [ihval (2 ^ 3), hJ8]
          have hcross : χu m * χv (2 ^ 3) = 1 := by
            rw [hum, hvm8, ← Int.cast_mul]
            have hrel : ZMod.χ₈' (m : ZMod 8)
                = ZMod.χ₄ (m : ZMod 4) * ZMod.χ₈ (m : ZMod 8) := by
              simpa using ZMod.χ₈'_eq_χ₄_mul_χ₈ (m : ZMod 8)
            rw [hrel, hchi4m]
            rw [show (1 : ℤ) * ZMod.χ₈ (m : ZMod 8) * ZMod.χ₈ (m : ZMod 8) ^ 3
                = ZMod.χ₈ (m : ZMod 8) ^ 4 by ring]
            rw [hchi8four]
            norm_num
          have hg1 : ch07Gauss (2 ^ 3) χu = 2 * (Real.sqrt 2 : ℂ) * Complex.I :=
            gauss_eight' h8'
          have hg := GaussCRT.crt_gauss (2 ^ 3) m (by norm_num) hm3 huv χ χu χv hχ.1 hcu hcv hfac
          rw [hg1, ihgauss, hcross, hm4] at hg
          norm_num at hg
          rw [show (2 ^ 3 : ℕ) * m = 8 * m by norm_num]
          rw [hg, hsqrt8]
          ring

end
end RNotes.P2M.PartI.GaussSign


