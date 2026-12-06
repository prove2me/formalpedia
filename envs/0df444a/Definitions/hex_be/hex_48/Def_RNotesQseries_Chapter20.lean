-- Prove2me | Definitions.hex_be.hex_48.Def_RNotesQseries_Chapter20
-- name    : RNotesQseries_Chapter20
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:35:34.699474+00:00
-- url     : https://prove2.me/theorems/be4897fc-f3f9-5af0-baf3-830e9766d376
-- title:
--   q-series library module Chapter20 (rnote support copy)
-- statement:
--   Support module `Chapter20` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 31 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter20 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_7e.hex_54.Def_RNotesQseries_Pending_Chapter15_FormalDeriv
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 20 — Modular discriminant Δ and the Ramanujan τ-function

⚠️  **AUX CHAPTER — full modularity of Δ(τ) OPEN**.

Per `PLAYBOOK_AUDIT.md` (2026-05-22): this file is the formal-PS landing
strip for the Ramanujan τ-function and the discriminant.  Genuine
results proved here:

  • Values: `ramanujanTau_zero .. ramanujanTau_fifty` matching OEIS A000594
  • Multiplicativity checks at coprime factor pairs up to 50
  • Prime-power Hecke recursion checks for p ∈ {2, 3, 5, 7} up to 50
  • Log-derivative recurrence for all `n ≥ 2`
  • Parity theorem: `τ(n)` is odd iff `n` is an odd square
  • Mod-691 congruence `τ(n) ≡ σ₁₁(n)` verified through `n ≤ 50`
  • Mod-p congruences: `ramanujanTau_p_mod_p` for `p ∈ {2,3,5,7}`
  • n = 0 unconditional Ramanujan trio:
    `ramanujan_partition_four_mod_five`, `_five_mod_seven`,
    `_six_mod_eleven`
  • Frobenius: `discriminantPS_pow_eq_expand`
  • Algebraic structure: `etaPS_isUnit`, `discriminantPS_not_isUnit`,
    `discriminantPS_eq_X_mul_etaPS_pow_24`,
    `discriminantPS_eq_X_mul_tprod_pow_24`

**Chan's Ch 20 main result — the modular invariance of Δ(τ) under
SL₂(ℤ) and the resulting full multiplicativity of `τ(n)` — is NOT
formalized here**, because the formal-PS approach does not see the
complex-analytic modularity directly; that requires Mathlib's
`ModularForm` infrastructure which is incomplete for the η-quotient
case.  Tracked as Tier 5 #18 in `TODO_THEOREMS.md`.
-/

namespace RNotesQseries
namespace PartIV
namespace Ch20

def _root_.Nat.divisorSum (n : Nat) (f : Nat → Nat) : Nat :=
  ∑ d ∈ Finset.Icc 1 n, if d ∣ n then f d else 0



section Field

variable {R : Type*} [Field R]






































































































































































































































































































end Field

section Complex

open Filter Topology





end Complex

/-! ### Formal power series eta and discriminant

We lift Chan's η and Δ to formal power series over a commutative ring, using
the partition generating function infrastructure from Chapter 19. -/

section FormalPS

open PowerSeries RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.Ch15FormalDeriv

variable (R : Type*) [CommRing R]

/-- The Dedekind eta function as a formal power series over `R` (without the
`q^{1/24}` prefactor): `η_PS = (q;q)_∞ = ∏(1 - q^n)`. -/
noncomputable def etaPS : R⟦X⟧ := qPochInfPS R

/-- The modular discriminant as a formal power series: `Δ_PS = X · η_PS^24`. -/
noncomputable def discriminantPS : R⟦X⟧ := PowerSeries.X * (etaPS R) ^ 24

/-- The coefficient sequence of `Δ_PS` is the Ramanujan τ function. -/
noncomputable def ramanujanTau (n : Nat) : R := (discriminantPS R).coeff n



/-- The constant term of η_PS is 1. -/
@[simp] theorem coeff_zero_etaPS : (etaPS R).coeff 0 = 1 := by
  unfold etaPS; exact coeff_zero_qPochInfPS R

/-- Δ_PS has zero constant term: `τ(0) = 0`. -/
@[simp] theorem ramanujanTau_zero : ramanujanTau R 0 = 0 := by
  unfold ramanujanTau discriminantPS
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
    zero_mul]

/-- The first nontrivial coefficient: `τ(1) = 1`. -/
theorem ramanujanTau_one : ramanujanTau R 1 = 1 := by
  unfold ramanujanTau discriminantPS
  rw [PowerSeries.coeff_succ_X_mul]
  -- ((etaPS R)^24).coeff 0 = (constantCoeff)((etaPS R))^24 = 1^24 = 1
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_etaPS, one_pow]





























-- B2 small case verifications removed (they don't help the general proof).
-- General B2 target: (qPochInfPS R)^3 = jacobiThetaPS R requires Sylvester
-- combinatorial or analytic-formal bridge.

/-! ### Unconditional Ramanujan congruence: p(4) ≡ 0 (mod 5)

Closing the n=0 case of Ramanujan p(5n+4) ≡ 0 (mod 5) using the formal-PS
framework: compute `((q;q)∞^4).coeff 4` directly via the coeff_four_pow helper
and the Euler-pentagonal coefficient values, then bridge to `partitionCount 4`
via `coeff_pochInfPow_eq_partitionCount_of_lt`. -/























/-! ### Extended Ramanujan τ values through 50 -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false



























/-! #### Certified fast evaluation of the coefficients of `η²⁴` up to `q⁴⁹`

`tauEtaPowVec 49 24` performs 24 truncated convolutions over `Vector`/`Fin` sums, which the
kernel evaluates slowly. Below, the same coefficients are computed by repeated squaring on plain
integer lists (`η² , η⁴, η⁸, η¹⁶`, then `η¹⁶ · η⁸`), five truncated products in all. Each list
product is proved to compute the coefficients of the power-series product
(`tauListMul_getD`), so the list for `η²⁴` equals the coefficients of `(etaPS ℤ)^24`; the vector
side equals them by `tauEtaPowVec_spec`. Only the final 50-entry comparison of the fast list with
the stated table is a kernel computation. -/





























/-- Port helper: `Vector.get` agrees with `getElem` (no simp lemma in Lean 4.33). -/
@[simp] theorem vector_get_eq_getElem_port {α : Type*} {n : Nat} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.1] := rfl









































































































































































/-! ### Hecke multiplicativity checks at coprime factor pairs up to 50 -/





























































/-! ### Prime-power Hecke recursion checks -/















/-! ### Parity and coefficient bounds through 50 -/































/-! ### Ramanujan's mod-691 congruence through 50 -/







/-! #### Formal Eisenstein series for the mod-691 route -/



















































/-! ### Log-derivative recurrence -/

noncomputable def divisorGeomPS (R : Type*) [CommRing R] (d : Nat) : R⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n ∧ 0 < n then (1 : R) else 0

@[simp] theorem coeff_divisorGeomPS (R : Type*) [CommRing R] (d n : Nat) :
    (divisorGeomPS R d).coeff n = if d ∣ n ∧ 0 < n then (1 : R) else 0 := by
  simp [divisorGeomPS]

private theorem coeff_X_pow_mul_eq_zero_of_lt (R : Type*) [CommRing R]
    (G : R⟦X⟧) {d n : Nat} (hnd : n < d) :
    (PowerSeries.X ^ d * G).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [PowerSeries.coeff_X_pow]
  split_ifs with hx1
  · have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  · simp

private theorem coeff_X_pow_mul_cases (R : Type*) [CommRing R]
    (G : R⟦X⟧) (d n : Nat) :
    (PowerSeries.X ^ d * G).coeff n = if d ≤ n then G.coeff (n - d) else 0 := by
  by_cases hdn : d ≤ n
  · have h := PowerSeries.coeff_X_pow_mul G d (n - d)
    rw [if_pos hdn]
    simpa [Nat.sub_add_cancel hdn, Nat.add_comm] using h
  · rw [if_neg hdn]
    exact coeff_X_pow_mul_eq_zero_of_lt R G (Nat.lt_of_not_ge hdn)

theorem one_sub_X_pow_mul_divisorGeomPS (R : Type*) [CommRing R] {d : Nat} (hd : 0 < d) :
    ((1 : R⟦X⟧) - PowerSeries.X ^ d) * divisorGeomPS R d = PowerSeries.X ^ d := by
  ext n
  rw [sub_mul]
  simp only [map_sub]
  rw [coeff_X_pow_mul_cases R (divisorGeomPS R d) d n]
  rw [PowerSeries.coeff_X_pow]
  by_cases hn0 : n = 0
  · subst n
    have hz : ¬ 0 = d := by omega
    simp [hz]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    by_cases hnd : n = d
    · subst n
      simp [hd]
    · have hlt : d < n := lt_of_le_of_ne hdn (Ne.symm hnd)
      have hn_minus_pos : 0 < n - d := Nat.sub_pos_of_lt hlt
      by_cases hdiv : d ∣ n
      · have hdiv_sub : d ∣ n - d := by
          rcases hdiv with ⟨a, ha⟩
          have ha_pos : 0 < a := by
            by_contra haz
            have ha0 : a = 0 := Nat.eq_zero_of_not_pos haz
            simp [ha0] at ha
            omega
          refine ⟨a - 1, ?_⟩
          calc
            n - d = d * a - d := by rw [ha]
            _ = d * a - d * 1 := by simp
            _ = d * (a - 1) := by rw [← Nat.mul_sub_left_distrib]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        simp [hdiv, hdiv_sub, hn_minus_pos, hnpos, hnd]
      · have hdiv_sub_false : ¬ d ∣ n - d := by
          intro hs
          apply hdiv
          rcases hs with ⟨a, ha⟩
          refine ⟨a + 1, ?_⟩
          calc
            n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
            _ = d * a + d := by rw [ha]
            _ = d * (a + 1) := by ring
        simp [hdiv, hdiv_sub_false, hn_minus_pos, hnd]
  · rw [if_neg hdn]
    have hx : ¬ (d ∣ n ∧ 0 < n) := by
      intro h
      exact hdn (Nat.le_of_dvd h.2 h.1)
    have hne : ¬ n = d := by omega
    simp [hx, hne]

noncomputable def qPochFinitePS (R : Type*) [CommRing R] (N : Nat) : R⟦X⟧ :=
  ∏ i ∈ Finset.range N, ((1 : R⟦X⟧) - PowerSeries.X ^ (i + 1))

noncomputable def finiteDivisorSigmaPS (R : Type*) [CommRing R] (N : Nat) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ d ∈ Finset.Icc 1 N, if d ∣ n ∧ 0 < n then ((d : Nat) : R) else 0

@[simp] theorem coeff_finiteDivisorSigmaPS (R : Type*) [CommRing R] (N n : Nat) :
    (finiteDivisorSigmaPS R N).coeff n =
      ∑ d ∈ Finset.Icc 1 N, if d ∣ n ∧ 0 < n then ((d : Nat) : R) else 0 := by
  simp [finiteDivisorSigmaPS]

theorem finiteDivisorSigmaPS_succ (R : Type*) [CommRing R] (N : Nat) :
    finiteDivisorSigmaPS R (N + 1) =
      finiteDivisorSigmaPS R N +
        PowerSeries.C (((N + 1 : Nat) : R)) * divisorGeomPS R (N + 1) := by
  ext n
  rw [coeff_finiteDivisorSigmaPS, map_add, PowerSeries.coeff_C_mul, coeff_divisorGeomPS,
    coeff_finiteDivisorSigmaPS]
  rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
  by_cases h : (N + 1) ∣ n ∧ 0 < n <;> simp [h]

theorem thetaOp_X_pow (R : Type*) [CommRing R] (d : Nat) :
    thetaOp (PowerSeries.X ^ d : R⟦X⟧) = PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  ext n
  rw [coeff_thetaOp, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h <;> subst_vars <;> simp





theorem thetaOp_one_sub_X_pow (R : Type*) [CommRing R] (d : Nat) :
    thetaOp ((1 : R⟦X⟧) - PowerSeries.X ^ d) =
      -PowerSeries.C (d : R) * PowerSeries.X ^ d := by
  rw [thetaOp_sub, thetaOp_one, thetaOp_X_pow]
  ring

theorem qPochFinitePS_succ (R : Type*) [CommRing R] (N : Nat) :
    qPochFinitePS R (N + 1) =
      qPochFinitePS R N * ((1 : R⟦X⟧) - PowerSeries.X ^ (N + 1)) := by
  simp [qPochFinitePS, Finset.prod_range_succ]

theorem thetaOp_qPochFinitePS (R : Type*) [CommRing R] (N : Nat) :
    thetaOp (qPochFinitePS R N) =
      -qPochFinitePS R N * finiteDivisorSigmaPS R N := by
  induction N with
  | zero =>
      have hzero : finiteDivisorSigmaPS R 0 = 0 := by
        ext n
        simp [finiteDivisorSigmaPS]
      simp [qPochFinitePS, hzero]
  | succ N ih =>
      rw [qPochFinitePS_succ, finiteDivisorSigmaPS_succ]
      rw [thetaOp_mul, thetaOp_one_sub_X_pow, ih]
      have hgeom := one_sub_X_pow_mul_divisorGeomPS R (d := N + 1) (by omega)
      calc
        (qPochFinitePS R N * (-C ↑(N + 1) * X ^ (N + 1)) +
            ((1 : R⟦X⟧) - X ^ (N + 1)) * (-qPochFinitePS R N * finiteDivisorSigmaPS R N))
            = -qPochFinitePS R N * finiteDivisorSigmaPS R N * ((1 : R⟦X⟧) - X ^ (N + 1)) +
              -qPochFinitePS R N * (C ↑(N + 1) * X ^ (N + 1)) := by ring
        _ = -qPochFinitePS R N * finiteDivisorSigmaPS R N * ((1 : R⟦X⟧) - X ^ (N + 1)) +
              -qPochFinitePS R N *
                (C ↑(N + 1) * (((1 : R⟦X⟧) - X ^ (N + 1)) * divisorGeomPS R (N + 1))) := by
                rw [hgeom]
        _ = -(qPochFinitePS R N * ((1 : R⟦X⟧) - X ^ (N + 1))) *
              (finiteDivisorSigmaPS R N + C ↑(N + 1) * divisorGeomPS R (N + 1)) := by ring

noncomputable def divisorSigmaPS (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.divisorSum n id : Nat) : R)

@[simp] theorem coeff_divisorSigmaPS (R : Type*) [CommRing R] (n : Nat) :
    (divisorSigmaPS R).coeff n = ((Nat.divisorSum n id : Nat) : R) := by
  simp [divisorSigmaPS]

theorem coeff_finiteDivisorSigmaPS_eq_divisorSum
    (R : Type*) [CommRing R] {N n : Nat} (hnN : n ≤ N) :
    (finiteDivisorSigmaPS R N).coeff n = (Nat.divisorSum n id : R) := by
  rw [coeff_finiteDivisorSigmaPS, Nat.divisorSum]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hsubset : Finset.Icc 1 n ⊆ Finset.Icc 1 N := by
      intro d hd
      rw [Finset.mem_Icc] at hd ⊢
      exact ⟨hd.1, le_trans hd.2 hnN⟩
    rw [Finset.sum_subset hsubset]
    · push_cast
      apply Finset.sum_congr rfl
      intro d hd
      simp [hnpos]
    · intro d hdN hdnot
      rw [Finset.mem_Icc] at hdN
      have hdn : n < d := by
        have hnotle : ¬ d ≤ n := by
          intro hle
          exact hdnot (by rw [Finset.mem_Icc]; exact ⟨hdN.1, hle⟩)
        omega
      have hnotdiv : ¬ d ∣ n := by
        intro hdiv
        have dle : d ≤ n := Nat.le_of_dvd hnpos hdiv
        omega
      simp [hnotdiv]

theorem coeff_etaPS_eq_qPochFinitePS (k N : Nat) (hkN : k < N) :
    (etaPS ℤ).coeff k = (qPochFinitePS ℤ N).coeff k := by
  unfold etaPS qPochFinitePS
  exact RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt ℤ k N hkN

theorem coeff_qPochFinitePS_mul_finiteDivisorSigmaPS_eq_etaPS_mul_divisorSigmaPS
    (n N : Nat) (hN : n < N) :
    (qPochFinitePS ℤ N * finiteDivisorSigmaPS ℤ N).coeff n =
      (etaPS ℤ * divisorSigmaPS ℤ).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 < N := by omega
  have hp2 : p.2 ≤ N := by omega
  rw [← coeff_etaPS_eq_qPochFinitePS p.1 N hp1]
  rw [coeff_finiteDivisorSigmaPS_eq_divisorSum ℤ (N := N) (n := p.2) hp2]
  rw [coeff_divisorSigmaPS]

theorem thetaOp_etaPS_eq_neg_etaPS_mul_divisorSigmaPS :
    thetaOp (etaPS ℤ) = -etaPS ℤ * divisorSigmaPS ℤ := by
  ext n
  let N := n + 1
  have hN : n < N := by omega
  have hfin := congrArg (fun f : ℤ⟦X⟧ => f.coeff n) (thetaOp_qPochFinitePS ℤ N)
  have hleft : (thetaOp (etaPS ℤ)).coeff n =
      (thetaOp (qPochFinitePS ℤ N)).coeff n := by
    rw [coeff_thetaOp, coeff_thetaOp, coeff_etaPS_eq_qPochFinitePS n N hN]
  have hprod := coeff_qPochFinitePS_mul_finiteDivisorSigmaPS_eq_etaPS_mul_divisorSigmaPS n N hN
  calc
    (thetaOp (etaPS ℤ)).coeff n
        = (thetaOp (qPochFinitePS ℤ N)).coeff n := hleft
    _ = (-qPochFinitePS ℤ N * finiteDivisorSigmaPS ℤ N).coeff n := hfin
    _ = (-(qPochFinitePS ℤ N * finiteDivisorSigmaPS ℤ N)).coeff n := by rw [neg_mul]
    _ = (-(etaPS ℤ * divisorSigmaPS ℤ)).coeff n := by
          simpa only [map_neg] using congrArg Neg.neg hprod
    _ = (-etaPS ℤ * divisorSigmaPS ℤ).coeff n := by rw [neg_mul]

theorem thetaOp_discriminantPS_eq :
    thetaOp (discriminantPS ℤ) =
      discriminantPS ℤ - (24 : ℤ⟦X⟧) * discriminantPS ℤ * divisorSigmaPS ℤ := by
  unfold discriminantPS
  rw [thetaOp_mul, thetaOp_X, thetaOp_pow, thetaOp_etaPS_eq_neg_etaPS_mul_divisorSigmaPS]
  norm_num
  ring





/-! ### Ramanujan τ congruences at primes p ∈ {2, 3, 5, 7}

For the Ramanujan tau function, classical results show `τ(p) ≡ 0 (mod p)` for certain
small primes (and more generally `τ(p) ≡ 1 + p¹¹ (mod 691)` etc.). We verify the
prime divisibility for p = 2, 3, 5, 7 directly from the computed values. -/









/-! ### Chan Theorem 20.1 / Ono target -/











/-- The Ramanujan tau generating function `Δ_PS` factors as `X · η^24`. -/
theorem discriminantPS_eq_X_mul_etaPS_pow_24 :
    discriminantPS R = PowerSeries.X * (etaPS R) ^ 24 := rfl

section DiscriminantEulerProduct

open scoped PowerSeries.WithPiTopology





end DiscriminantEulerProduct

/-- **Naturality of etaPS** under ring homs (= map_qPochInfPS via definitional equality). -/
theorem map_etaPS {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (etaPS R) = etaPS S :=
  RNotesQseries.PartIV.Ch19.map_qPochInfPS f

/-- **Naturality of discriminantPS**: for `f : R →+* S`,
`PowerSeries.map f (discriminantPS R) = discriminantPS S`. -/
theorem map_discriminantPS {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (discriminantPS R) = discriminantPS S := by
  rw [discriminantPS_eq_X_mul_etaPS_pow_24, discriminantPS_eq_X_mul_etaPS_pow_24,
      map_mul, map_pow, PowerSeries.map_X, map_etaPS]











end FormalPS

end Ch20
end PartIV
end RNotesQseries


