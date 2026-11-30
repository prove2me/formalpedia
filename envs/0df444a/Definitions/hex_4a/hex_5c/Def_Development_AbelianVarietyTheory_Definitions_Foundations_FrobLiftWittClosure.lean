-- Prove2me | Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:40.725323+00:00
-- url     : https://prove2.me/theorems/4a5c7a14-5ed4-41c1-bdbf-a44f0c2850f7
-- title:
--   Frob Lift Witt Closure
-- statement:
--   Definitions and structural lemmas for Frob Lift Witt Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
namespace GlobalTheory.Col.Model
open GlobalTheory.Col
section Free
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
abbrev om : PowerSeries R := (1 + X) ^ p - 1
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma exists_eq_smul_of_map_quotient_eq_zero (g : R⟦X⟧)
    (hg : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) g = 0) :
    ∃ d : R⟦X⟧, g = (p : R) • d := by
  have h : ∀ n, ∃ c : R, coeff n g = p * c := fun n => by
    have := congrArg (coeff n) hg
    rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    exact this
  choose c hc using h
  exact ⟨PowerSeries.mk c, by ext n; simp [hc]⟩
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma prime_dvd_coeff_one_add_X_pow_sub_one_sub_X_pow (n : ℕ) :
    (p : R) ∣ coeff n (((1 : PowerSeries R) + X) ^ p - 1 - X ^ p) := by
  have h : ((1 : PowerSeries R) + X) ^ p = (((1 + Polynomial.X) ^ p : Polynomial R) : PowerSeries R) := by
    simp
  rw [h, map_sub, map_sub, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, coeff_one, coeff_X_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp.out.ne_zero.symm]
  · by_cases hnp : n = p
    · subst hnp; simp [hp.out.ne_zero]
    · by_cases hlt : n < p
      · rw [if_neg hn.ne', if_neg hnp, sub_zero, sub_zero]
        exact Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp.out hn.ne' hlt)
      · rw [Nat.choose_eq_zero_of_lt (by omega), if_neg hn.ne', if_neg hnp]
        simp
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma map_quotient_one_add_X_pow_sub_one :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) ((1 + X) ^ p - 1 : R⟦X⟧) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) (X ^ p) := by
  ext n
  rw [coeff_map, coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub]
  exact prime_dvd_coeff_one_add_X_pow_sub_one_sub_X_pow p n
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma map_quotient_phi_eq_map_expand (f : R⟦X⟧) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) (_root_.GlobalTheory.Col.phi p hp.out.pos f) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) (expand p hp.out.ne_zero f) := by
  unfold _root_.GlobalTheory.Col.phi
  rw [PowerSeries.coe_substAlgHom, expand_apply]
  have h1 := map_subst (_root_.GlobalTheory.Col.hasSubst_om (R := R) p hp.out.pos)
    (h := Ideal.Quotient.mk (Ideal.span {(p : R)})) f
  have h2 := map_subst (HasSubst.X_pow (R := R) hp.out.ne_zero)
    (h := Ideal.Quotient.mk (Ideal.span {(p : R)})) f
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _
  rw [h1, h2]
  congr 1
  exact map_quotient_one_add_X_pow_sub_one p
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma exists_phi_sub_expand_eq_smul (f : R⟦X⟧) :
    ∃ d : R⟦X⟧, _root_.GlobalTheory.Col.phi p hp.out.pos f - expand p hp.out.ne_zero f = (p : R) • d :=
  exists_eq_smul_of_map_quotient_eq_zero p _ (by rw [map_sub, map_quotient_phi_eq_map_expand, sub_self])
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma exists_sum_phi_eq_sum_expand_add_smul (g : Fin p → R⟦X⟧) :
    ∃ D : R⟦X⟧, ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (g i) * X ^ (i : ℕ) =
      ∑ i, expand p hp.out.ne_zero (g i) * X ^ (i : ℕ) + (p : R) • D := by
  choose d hd using fun i => exists_phi_sub_expand_eq_smul p (g i)
  refine ⟨∑ i, d i * X ^ (i : ℕ), ?_⟩
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_mul_assoc, ← hd i]
  ring
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma not_dvd_mul_add_sub_of_ne {n : ℕ} {i j : Fin p} (hij : i ≠ j) (hle : (i : ℕ) ≤ p * n + j) :
    ¬ p ∣ p * n + j - i := by
  intro hdvd
  have h1 : (p : ℤ) ∣ ((p * n + j - i : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  push_cast [Nat.cast_sub hle] at h1
  have h2 : (p : ℤ) ∣ (j : ℤ) - i := by
    have h3 : (j : ℤ) - i = (p * n + j - i) - p * n := by ring
    rw [h3]
    exact dvd_sub h1 (dvd_mul_right _ _)
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 (by
    have := i.isLt; have := j.isLt
    rw [abs_lt]; constructor <;> omega)
  exact hij (Fin.ext (by omega))
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma coeff_sum_expand_mul_X_pow (g : Fin p → R⟦X⟧) (n : ℕ) (j : Fin p) :
    coeff (p * n + j) (∑ i, expand p hp.out.ne_zero (g i) * X ^ (i : ℕ)) = coeff n (g j) := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [coeff_mul_X_pow, coeff_expand_mul]
  · intro i _ hij
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · exact coeff_expand_of_not_dvd p hp.out.ne_zero _ (not_dvd_mul_add_sub_of_ne p hij hle)
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma sum_expand_mk_coeff_mul_X_pow_eq (h : R⟦X⟧) :
    ∑ i : Fin p, expand p hp.out.ne_zero (PowerSeries.mk fun n => coeff (p * n + i) h) * X ^ (i : ℕ) = h := by
  ext m
  have hm := coeff_sum_expand_mul_X_pow p (fun i : Fin p => PowerSeries.mk fun n => coeff (p * n + i) h)
    (m / p) ⟨m % p, Nat.mod_lt _ hp.out.pos⟩
  simp only [Nat.div_add_mod, coeff_mk] at hm
  rw [hm]
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma eq_zero_of_sum_expand_mul_X_pow_eq_zero (g : Fin p → R⟦X⟧)
    (hg : ∑ i, expand p hp.out.ne_zero (g i) * X ^ (i : ℕ) = 0) (j : Fin p) : g j = 0 := by
  ext n
  rw [← coeff_sum_expand_mul_X_pow p g n j, hg, map_zero, map_zero]
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
variable [IsAdicComplete (Ideal.span {(p : R)}) R] in
theorem _root_.GlobalTheory.Col.Model.indep (hu : (p : R) ∈ nonunits R) (g : Fin p → PowerSeries R)
    (hg : ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (g i) * X ^ (i : ℕ) = 0) (i : Fin p) : g i = 0 := by
  have key : ∀ k : ℕ, ∃ w : Fin p → R⟦X⟧, ∀ i, g i = ((p : R) ^ k) • w i := by
    intro k
    induction k with
    | zero => exact ⟨g, fun i => by simp⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨D, hD⟩ := exists_sum_phi_eq_sum_expand_add_smul p w
      have hψ : ((p : R) ^ k) • ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (w i) * X ^ (i : ℕ) = 0 := by
        rw [← hg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hw i, map_smul, smul_mul_assoc]
      rw [hD, smul_add, smul_smul, ← pow_succ] at hψ
      have h0 : ∑ i, expand p hp.out.ne_zero
          (g i + ((p : R) ^ (k + 1)) • PowerSeries.mk fun n => coeff (p * n + i) D) * X ^ (i : ℕ) = 0 := by
        simp only [map_add, map_smul, add_mul, smul_mul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum,
          sum_expand_mk_coeff_mul_X_pow_eq, hw]
        exact hψ
      refine ⟨fun i => -PowerSeries.mk fun n => coeff (p * n + i) D, fun i => ?_⟩
      have := eq_zero_of_sum_expand_mul_X_pow_eq_zero p _ h0 i
      rw [smul_neg, eq_neg_iff_add_eq_zero]
      exact this
  ext n
  rw [map_zero]
  refine IsHausdorff.haus' (I := Ideal.span {(p : R)}) (coeff n (g i)) fun k => ?_
  obtain ⟨w, hw⟩ := key k
  rw [SModEq.sub_mem, sub_zero, hw i, coeff_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k) Submodule.mem_top
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
lemma mem_span_pow_smul_univ_iff_eq_pow_mul (K : ℕ) (x : R) :
    x ∈ ((Ideal.span {(p : R)}) ^ K • ⊤ : Submodule R R) ↔ ∃ c, x = (p : R) ^ K * c := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, mul_comm]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_comm]⟩
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] in
variable [IsAdicComplete (Ideal.span {(p : R)}) R] in
theorem _root_.GlobalTheory.Col.Model.spans (hu : (p : R) ∈ nonunits R) (h : PowerSeries R) :
    ∃ g : Fin p → PowerSeries R, h = ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (g i) * X ^ (i : ℕ) := by
  set ψ : (Fin p → R⟦X⟧) → R⟦X⟧ := fun g => ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (g i) * X ^ (i : ℕ)
    with hψdef
  have ψ_add : ∀ a b, ψ (a + b) = ψ a + ψ b := fun a b => by
    simp only [hψdef, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have ψ_smul : ∀ (c : R) a, ψ (c • a) = c • ψ a := fun c a => by
    simp only [hψdef, Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum]
  have ψ_zero : ψ 0 = 0 := by simp [hψdef]
  have step : ∀ h : R⟦X⟧, ∃ g : Fin p → R⟦X⟧, ∃ h' : R⟦X⟧, h = ψ g + (p : R) • h' := by
    intro h
    obtain ⟨D, hD⟩ := exists_sum_phi_eq_sum_expand_add_smul p (fun i => PowerSeries.mk fun n => coeff (p * n + i) h)
    rw [sum_expand_mk_coeff_mul_X_pow_eq] at hD
    refine ⟨fun i => PowerSeries.mk fun n => coeff (p * n + i) h, -D, ?_⟩
    simp only [hψdef]
    rw [hD, smul_neg]
    abel
  choose G H hGH using step
  let hs : ℕ → R⟦X⟧ := fun k => Nat.rec h (fun _ x => H x) k
  have hs_succ : ∀ k, hs (k + 1) = H (hs k) := fun k => rfl
  let A : ℕ → Fin p → R⟦X⟧ := fun K => ∑ k ∈ Finset.range K, ((p : R) ^ k) • G (hs k)
  have hA : ∀ K, h = ψ (A K) + ((p : R) ^ K) • hs K := by
    intro K
    induction K with
    | zero =>
      show h = ψ (∑ k ∈ Finset.range 0, ((p : R) ^ k) • G (hs k)) + ((p : R) ^ 0) • h
      rw [Finset.sum_range_zero, ψ_zero, pow_zero, one_smul, zero_add]
    | succ K ih =>
      conv_lhs => rw [ih]
      rw [show A (K + 1) = A K + ((p : R) ^ K) • G (hs K) from Finset.sum_range_succ _ _, ψ_add, ψ_smul,
        hs_succ]
      conv_lhs => rw [hGH (hs K)]
      rw [smul_add, smul_smul, ← pow_succ]
      abel
  have hcauchy : ∀ (i : Fin p) (n : ℕ) {a b : ℕ}, a ≤ b →
      coeff n (A a i) ≡ coeff n (A b i) [SMOD ((Ideal.span {(p : R)}) ^ a • ⊤ : Submodule R R)] := by
    intro i n a b hab
    rw [SModEq.sub_mem, mem_span_pow_smul_univ_iff_eq_pow_mul]
    have hsplit : A b = A a + ∑ k ∈ Finset.Ico a b, ((p : R) ^ k) • G (hs k) := by
      simp only [A]
      rw [Finset.sum_range_add_sum_Ico _ hab]
    rw [hsplit]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, coeff_smul, smul_eq_mul,
      sub_add_cancel_left]
    refine ⟨-∑ k ∈ Finset.Ico a b, (p : R) ^ (k - a) * coeff n (G (hs k) i), ?_⟩
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hk).1]
  have hlim : ∀ (i : Fin p) (n : ℕ), ∃ L : R, ∀ K,
      coeff n (A K i) ≡ L [SMOD ((Ideal.span {(p : R)}) ^ K • ⊤ : Submodule R R)] :=
    fun i n => IsPrecomplete.prec' _ (hcauchy i n)
  choose L hL using hlim
  refine ⟨fun i => PowerSeries.mk (L i), ?_⟩
  show h = ψ (fun i => PowerSeries.mk (L i))
  rw [← sub_eq_zero]
  ext m
  rw [map_zero]
  refine IsHausdorff.haus' (I := Ideal.span {(p : R)}) _ fun K => ?_
  rw [SModEq.sub_mem, sub_zero, mem_span_pow_smul_univ_iff_eq_pow_mul]
  have hΔ : ∀ (i : Fin p) (n : ℕ), ∃ c, coeff n (A K i) - L i n = (p : R) ^ K * c :=
    fun i n => (mem_span_pow_smul_univ_iff_eq_pow_mul p K _).1 (SModEq.sub_mem.1 (hL i n K))
  choose c hc using hΔ
  have hdiff : A K - (fun i => PowerSeries.mk (L i)) = ((p : R) ^ K) • (fun i => PowerSeries.mk (c i)) := by
    funext i
    ext n
    simp [hc]
  have e1 : ψ (A K) = ψ (fun i => PowerSeries.mk (L i)) + ((p : R) ^ K) • ψ (fun i => PowerSeries.mk (c i)) := by
    rw [← ψ_smul, ← ψ_add, ← hdiff, add_sub_cancel]
  have e2 : h - ψ (fun i => PowerSeries.mk (L i)) = ((p : R) ^ K) • (hs K + ψ (fun i => PowerSeries.mk (c i))) := by
    conv_lhs => rw [hA K]
    rw [e1, smul_add]
    abel
  rw [e2, coeff_smul]
  exact ⟨_, rfl⟩
end Free
def Up (R : Type) [CommRing R] (_p : ℕ) : Type := PowerSeries R
instance (R : Type) [CommRing R] (p : ℕ) : CommRing (Up R p) := inferInstanceAs (CommRing (PowerSeries R))
instance (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] : Algebra (PowerSeries R) (Up R p) :=
  RingHom.toAlgebra (S := Up R p) (phi (R := R) p hp.out.pos).toRingHom
section Basis
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
def basis (hu : (p : R) ∈ nonunits R) : Module.Basis (Fin p) (PowerSeries R) (Up R p) :=
  Module.Basis.mk (v := fun i => (show Up R p from (X : PowerSeries R) ^ (i : ℕ)))
    (Fintype.linearIndependent_iff.2 fun g hg i => indep p hu g hg i)
    (fun h _ => by
      obtain ⟨g, hg⟩ := spans p hu h
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨g, hg.symm⟩)
end Basis
def UpL (R : Type) [CommRing R] (p m : ℕ) (_hm : 1 ≤ m) : Type := lev R p (m + 1)
instance (R : Type) [CommRing R] (p m : ℕ) (hm : 1 ≤ m) : CommRing (UpL R p m hm) := inferInstanceAs (CommRing (lev R p (m + 1)))
instance (R : Type) [CommRing R] (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) : Algebra (lev R p m) (UpL R p m hm) :=
  RingHom.toAlgebra (S := UpL R p m hm) (up (R := R) p m hm)
section Level
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
def toUp (p : ℕ) (h : PowerSeries R) : Up R p := h
def toUpL (p m : ℕ) (hm : 1 ≤ m) (x : lev R p (m + 1)) : UpL R p m hm := x
theorem up_ev (g : PowerSeries R) : up p m hm (ev R p m g) = ev R p (m + 1) (phi p hp.out.pos g) := rfl
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
open PowerSeries in
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m) in
variable [IsAdicComplete (Ideal.span {(p : R)}) R] in
theorem _root_.GlobalTheory.Col.Model.indepL (hu : (p : R) ∈ nonunits R) (x : Fin p → _root_.GlobalTheory.Col.lev R p m)
    (hx : ∑ i, _root_.GlobalTheory.Col.up p m hm (x i) * _root_.GlobalTheory.Col.ev R p (m + 1) (X ^ (i : ℕ)) = 0) (i : Fin p) : x i = 0 := by
  have hsurj : Function.Surjective (_root_.GlobalTheory.Col.ev R p m) := Ideal.Quotient.mk_surjective
  choose g hg using fun i => hsurj (x i)
  have hzero : _root_.GlobalTheory.Col.ev R p (m + 1)
      (∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos (g i) * X ^ (i : ℕ)) = 0 := by
    rw [map_sum, ← hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← _root_.GlobalTheory.Col.Model.up_ev p m hm, hg]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hzero)
  obtain ⟨d, hd⟩ := _root_.GlobalTheory.Col.Model.spans p hu k
  have hdiff : ∑ i, _root_.GlobalTheory.Col.phi p hp.out.pos
      (g i - d i * _root_.GlobalTheory.Col.cyc R p m) * X ^ (i : ℕ) = 0 := by
    simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← hk, hd, Finset.sum_mul, ← _root_.GlobalTheory.Col.phi_cyc p m hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hgi := _root_.GlobalTheory.Col.Model.indep p hu _ hdiff i
  rw [sub_eq_zero] at hgi
  rw [← hg, hgi, map_mul, _root_.GlobalTheory.Col.ev_cyc_self, mul_zero]
def basisL (hu : (p : R) ∈ nonunits R) : Module.Basis (Fin p) (lev R p m) (UpL R p m hm) :=
  Module.Basis.mk (v := fun i => toUpL p m hm (ev R p (m + 1) ((X : PowerSeries R) ^ (i : ℕ))))
    (Fintype.linearIndependent_iff.2 fun g hg i => indepL p m hm hu g hg i)
    (fun x _ => by
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective (show lev R p (m + 1) from x)
      obtain ⟨g, hg⟩ := spans p hu h
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ev R p m (g i), ?_⟩
      change ∑ i, up p m hm (ev R p m (g i)) * ev R p (m + 1) (X ^ (i : ℕ)) = ev R p (m + 1) h
      rw [hg, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, up_ev])
end Level
end GlobalTheory.Col.Model


