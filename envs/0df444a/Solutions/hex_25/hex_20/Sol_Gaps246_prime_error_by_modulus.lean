-- Prove2me | solution 1 for Gaps246.prime_error_by_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:48:32.736236+00:00
-- url     : https://prove2.me/submissions/1c94b8c1-a871-456f-be80-64617f3c7da9

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta
/- Adapted from Axiom Math PrimeGapsLib (Apache 2.0).
Discrete/FinMulAntidiag, ArithmeticFunction/Tau, Sieve/S2m/Error/Basic. -/
set_option maxHeartbeats 2400000
section
open Finset Nat

-- move
@[simp] theorem Fin.insertNthEquiv_apply'
    {n : ℕ} {α : Fin (n + 1) → Type*} {p : Fin (n + 1)}
    {q : α p × ((i : _) → α (p.succAbove i))} : p.insertNthEquiv α q = p.insertNth q.1 q.2 := rfl

namespace Nat

@[simp] theorem finMulAntidiag_zero_fst {n : ℕ} :
    (0).finMulAntidiag n = if n = 1 then {![]} else ∅ := by
  obtain rfl | hn := eq_or_ne n 1 <;>
  simp [Finset.ext_iff, *, eq_comm, Unique.eq_default ![]]

@[simp] theorem finMulAntidiag_one_fst {n : ℕ} :
    (1).finMulAntidiag n = if n = 0 then ∅ else {![n]} := by
  obtain rfl | hn := eq_or_ne n 0 <;>
  simp [Finset.ext_iff, *, eq_comm, funext_iff]

theorem image_finMulAntidiag_apply {r n : ℕ} {i : Fin r} (hr : r ≠ 1) :
    (r.finMulAntidiag n).image (· i) = n.divisors := ext fun d ↦ by
  simp_rw [mem_image, mem_finMulAntidiag, mem_divisors]
  have _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr <| by grind [i.pos]
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨?_, fun ⟨hdn, hn⟩ ↦ ?_⟩
  · rintro ⟨d, ⟨rfl, hn⟩, rfl⟩
    simp [dvd_prod_of_mem, hn]
  · refine ⟨Function.update (Function.update 1 j (n / d)) i d, ⟨?_, hn⟩, by simp⟩
    rw [prod_update_of_mem (by simp), prod_update_of_mem (by grind)]
    simp [Nat.mul_div_cancel' hdn]

theorem finMulAntidiag_filter_apply_eq {r n a : ℕ} {i : Fin (r + 1)} :
    {d ∈ (r + 1).finMulAntidiag n | d i = a} =
    if a ∣ n then (r.finMulAntidiag (n / a)).map
      ⟨i.insertNth a, Fin.insertNth_right_injective _⟩ else ∅ := ext fun d ↦ by
  obtain ⟨⟨b, d⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ ↦ ℕ) i).surjective d
  simp_rw [mem_filter, mem_ite, mem_map, Function.Embedding.coeFn_mk,
    mem_finMulAntidiag, notMem_empty, imp_false, not_not,
    show ∀ p q, (p → q) ∧ p ↔ p ∧ q by grind, Fin.insertNthEquiv_apply',
    Fin.insertNth_apply_same, Fin.prod_insertNth, Fin.insertNth_inj]
  constructor
  · rintro ⟨⟨rfl, hn⟩, rfl⟩
    grind [dvd_mul_right, mul_ne_zero_iff, Nat.mul_div_cancel_left]
  · rintro ⟨han, e, ⟨he, hna⟩, rfl, rfl⟩
    rw [he, Nat.mul_div_cancel' han]
    grind [Nat.div_ne_zero_iff.mp hna]

end Nat
open ArithmeticFunction zeta
local notation:max "τ " r:max => (ζ ^ r : ArithmeticFunction ℕ)
namespace ArithmeticFunction
lemma tau_apply_eq_card_finMulAntidiag {r n : ℕ} : (τ r) n = #(r.finMulAntidiag n) := by
  induction r generalizing n with
  | zero => simp [apply_ite, one_apply]
  | succ r ih =>
    obtain rfl | hn := eq_or_ne n 0
    · simp
    obtain rfl | hr := eq_or_ne r 0
    · simp [apply_ite]
    rw [pow_succ, mul_apply, card_eq_sum_card_image (· <| .last r),
      image_finMulAntidiag_apply (by grind), sum_divisorsAntidiagonal' (τ r · * ζ ·)]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_divisors] at ha
    simp_rw [finMulAntidiag_filter_apply_eq, if_pos ha.1, card_map, ih,
      zeta_apply_ne (ne_zero_of_dvd_ne_zero hn ha.1), mul_one]

end ArithmeticFunction
end
open ArithmeticFunction zeta
local notation:max "τ " r:max => (ζ ^ r : ArithmeticFunction ℕ)
namespace PairCount
def qMod {k : ℕ} (modW : ℕ) (d e : Fin k → ℕ) := modW * ∏ i, Nat.lcm (d i) (e i)
theorem zeta_pow_eq_tuple_card (r n : ℕ) (hn : 0 < n) : τ r n =
      #((Fintype.piFinset (fun _ : Fin r ↦ Finset.range (n + 1))).filter
        (fun a : Fin r → ℕ ↦ (∀ i, 1 ≤ a i) ∧ (∏ i, a i) = n)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hbridge : τ r n = {d : Fin r → ℕ | ∏ i, d i = n}.ncard := by
    rw [ArithmeticFunction.tau_apply_eq_card_finMulAntidiag, ← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [Nat.mem_finMulAntidiag, hn0]
  rw [hbridge, ← Set.ncard_coe_finset]
  congr 1
  ext d
  simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun hprod ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, hprod⟩, fun h ↦ h.2.2⟩
  · have := Nat.le_of_dvd hn (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    omega
  · exact Nat.pos_of_ne_zero fun hdi ↦ hn0 (hprod ▸ Finset.prod_eq_zero (Finset.mem_univ i) hdi)
lemma tau_pos {r n : ℕ} (hr : 0 < r) (hn : 0 < n) : 1 ≤ τ r n := by
  rw [zeta_pow_eq_tuple_card r n hn, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  have hval : ∀ i : Fin r, 1 ≤ (if i = (⟨0, hr⟩ : Fin r) then n else 1) ∧
      (if i = (⟨0, hr⟩ : Fin r) then n else 1) < n + 1 := fun i ↦ by
    by_cases h : i = (⟨0, hr⟩ : Fin r) <;> simp [h] <;> omega
  refine ⟨fun i ↦ if i = (⟨0, hr⟩ : Fin r) then n else 1, Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hval i).2, fun i ↦ (hval i).1, ?_⟩⟩
  simp [Finset.prod_ite_eq' Finset.univ (⟨0, hr⟩ : Fin r) (fun _ ↦ n)]

/-- `Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) = Nat.lcm a b` for `0 < a`. -/
lemma gcd_split_eq_lcm {a b : ℕ} (ha : 0 < a) :
    Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) = Nat.lcm a b := by
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b), ← Nat.gcd_mul_lcm a b,
    Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left b ha)]

/-- At most `τ (3 * k) q` pairs `(d, e) ∈ S ×ˢ S` share a given modulus `qMod modW d e = q`, by
splitting each coordinate as `gcd`, `dᵢ/gcd`, `eᵢ/gcd`. -/
lemma fiber_card_le_tau {k : ℕ} (hk : 0 < k) (modW : ℕ) (hWpos : 0 < modW) (S : Finset (Fin k → ℕ))
    (hS : ∀ d ∈ S, (∀ i, 0 < d i) ∧ Nat.Coprime (∏ i, d i) modW) (q : ℕ) :
    #{p ∈ (S ×ˢ S) | qMod modW p.1 p.2 = q} ≤
      τ (3 * k) q := by
  classical
  set Fib := {p ∈ (S ×ˢ S) | qMod modW p.1 p.2 = q} with hFibdef
  rcases Finset.eq_empty_or_nonempty Fib with hemp | ⟨p₀, hp₀⟩
  · simp [hemp]
  have hcoord : ∀ p ∈ Fib, (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
      (∀ i, Nat.Coprime (p.1 i) modW) ∧ (∀ i, Nat.Coprime (p.2 i) modW) := by
    intro p hp
    rw [hFibdef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, _⟩ := hp
    obtain ⟨hd1, hdcop⟩ := hS p.1 hp1
    obtain ⟨he1, hecop⟩ := hS p.2 hp2
    exact ⟨hd1, he1, fun i ↦ hdcop.coprime_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)),
      fun i ↦ hecop.coprime_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  have hqOf : ∀ p ∈ Fib, modW * ∏ i, Nat.lcm (p.1 i) (p.2 i) = q := by
    intro p hp
    rw [hFibdef, Finset.mem_filter] at hp
    simpa [qMod] using hp.2
  obtain ⟨hd0pos, he0pos, hd0cop, he0cop⟩ := hcoord p₀ hp₀
  set m := ∏ i, Nat.lcm (p₀.1 i) (p₀.2 i)
  have hmpos : 0 < m := Finset.prod_pos fun i _ ↦ Nat.lcm_pos (hd0pos i) (he0pos i)
  have hqval : q = modW * m := (hqOf p₀ hp₀).symm
  have hWm_cop : Nat.Coprime modW m :=
    (Nat.Coprime.prod_left fun i _ ↦ Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      ((hd0cop i).mul_left (he0cop i))).symm
  have h3k : 0 < 3 * k := by omega
  have htau_mono : τ (3 * k) m ≤ τ (3 * k) q := by
    rw [hqval, (ArithmeticFunction.isMultiplicative_zeta.pow (k := 3 * k)).map_mul_of_coprime
      hWm_cop]
    exact Nat.le_mul_of_pos_left _ (tau_pos h3k hWpos)
  refine le_trans ?_ htau_mono
  set T : Finset (Fin (3 * k) → ℕ) :=
    (Fintype.piFinset (fun _ : Fin (3 * k) ↦ Finset.range (m + 1))).filter
      (fun a : Fin (3 * k) → ℕ ↦ (∀ i, 1 ≤ a i) ∧ (∏ i, a i) = m) with hTdef
  rw [zeta_pow_eq_tuple_card (3 * k) m hmpos]
  change #Fib ≤ #T
  set eqv : Fin 3 × Fin k ≃ Fin (3 * k) := finProdFinEquiv
  set slot : Fin 3 → ℕ → ℕ → ℕ := fun s a b ↦
    if s = 0 then Nat.gcd a b else if s = 1 then a / Nat.gcd a b else b / Nat.gcd a b
    with hslot
  set Φ : ((Fin k → ℕ) × (Fin k → ℕ)) → (Fin (3 * k) → ℕ) := fun p j ↦
    slot (eqv.symm j).1 (p.1 (eqv.symm j).2) (p.2 (eqv.symm j).2) with hΦ
  apply Finset.card_le_card_of_injOn Φ
  · intro p hp
    obtain ⟨hp1pos, hp2pos, _, _⟩ := hcoord p hp
    have hpair_prod : (∏ j, Φ p j) = ∏ x : Fin 3 × Fin k, slot x.1 (p.1 x.2) (p.2 x.2) :=
      (Fintype.prod_equiv eqv _ (Φ p) fun x ↦ by simp [hΦ, Equiv.symm_apply_apply]).symm
    have hcoordlcm : ∀ i, slot 0 (p.1 i) (p.2 i) * slot 1 (p.1 i) (p.2 i) *
        slot 2 (p.1 i) (p.2 i) = Nat.lcm (p.1 i) (p.2 i) := fun i ↦ by
      simpa [hslot] using gcd_split_eq_lcm (hp1pos i)
    have hprodm : (∏ j, Φ p j) = ∏ i, Nat.lcm (p.1 i) (p.2 i) := by
      rw [hpair_prod, Fintype.prod_prod_type' (fun a b ↦ slot a (p.1 b) (p.2 b)),
        Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ ↦ (Fin.prod_univ_three _).trans (hcoordlcm i)
    have hprodq : ∏ i, Nat.lcm (p.1 i) (p.2 i) = m :=
      Nat.eq_of_mul_eq_mul_left hWpos (by rw [hqOf p hp, hqval])
    have hΦprod : (∏ j, Φ p j) = m := by rw [hprodm, hprodq]
    have hslotpos : ∀ j, 1 ≤ Φ p j := by
      intro j
      simp only [hΦ, hslot]
      set i := (eqv.symm j).2
      have hgi : 0 < Nat.gcd (p.1 i) (p.2 i) := Nat.gcd_pos_of_pos_left _ (hp1pos i)
      split_ifs
      · exact hgi
      · exact (Nat.one_le_div_iff hgi).mpr (Nat.le_of_dvd (hp1pos i) (Nat.gcd_dvd_left _ _))
      · exact (Nat.one_le_div_iff hgi).mpr (Nat.le_of_dvd (hp2pos i) (Nat.gcd_dvd_right _ _))
    simp only [hTdef, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_, hslotpos, hΦprod⟩
    have hdvd : Φ p j ∣ m := hΦprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have := Nat.le_of_dvd hmpos hdvd
    omega
  · intro p hp p' hp' hΦeq
    have hslot_eq : ∀ (s : Fin 3) (i : Fin k),
        slot s (p.1 i) (p.2 i) = slot s (p'.1 i) (p'.2 i) := fun s i ↦ by
      simpa only [hΦ, Equiv.symm_apply_apply] using congrFun hΦeq (eqv (s, i))
    have hcoords : ∀ i, p.1 i = p'.1 i ∧ p.2 i = p'.2 i := by
      intro i
      have hg := hslot_eq 0 i
      have ha := hslot_eq 1 i
      norm_num [hslot] at hg ha
      have hb : p.2 i / Nat.gcd (p.1 i) (p.2 i) = p'.2 i / Nat.gcd (p'.1 i) (p'.2 i) := by
        simpa [hslot, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          using hslot_eq 2 i
      -- rebuild each coordinate as `gcd * (coordinate / gcd)` and transport along `hg`, `ha`, `hb`
      exact ⟨by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (p.1 i) (p.2 i)),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left (p'.1 i) (p'.2 i)), ha, hg],
        by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right (p.1 i) (p.2 i)),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right (p'.1 i) (p'.2 i)), hb, hg]⟩
    ext i
    · exact (hcoords i).1
    · exact (hcoords i).2

end PairCount
theorem solution {k N : ℕ} (hk : 0 < k) (h : Fin k → ℕ) (v : ZMod (W N))
    (δ θ ε : ℝ) (E : ℕ → ℝ) (hn : ∀ q, 0 ≤ E q)
    (hm : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      (pairMod N d e : ℝ) ≤ (N:ℝ)^θ)
    (hb : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      |primeHits h N v m d e - expectedHits N d e| ≤ E (pairMod N d e)) :
    primeError h N v δ θ ε ≤ (k:ℝ) *
      ∑ q ∈ Icc 1 ⌊(N:ℝ)^θ⌋₊, (((ζ ^ (3*k) : ArithmeticFunction ℕ) q):ℝ) * E q := by
  classical
  let S := PG246Weights.domain k N δ θ ε
  have hs : ∀ d ∈ S, (∀ i, 0 < d i) ∧ Nat.Coprime (∏ i, d i) (W N) := by
    intro d hd
    unfold S PG246Weights.domain tuples at hd
    obtain ⟨hd,hc,_⟩ := mem_filter.mp hd
    exact ⟨fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i)).1,hc⟩
  let Q := Icc 1 ⌊(N:ℝ)^θ⌋₊
  let B := ∑ q ∈ Q, (τ (3*k) q:ℝ) * E q
  change _ ≤ (k:ℝ) * B
  have he : (k:ℝ)*B = ∑ _m : Fin k, B := by simp
  rw [he]
  unfold primeError
  refine sum_le_sum fun m _ => ?_
  let P := shortDomain N δ θ ε m ×ˢ primeDomain N δ θ ε m
  let g := fun p : (Fin k → ℕ) × (Fin k → ℕ) => pairMod N p.1 p.2
  have hsub : P ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).1,(mem_filter.mp b).1⟩
  have maps : ∀ p ∈ P, g p ∈ Q := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp (hsub hp)
    exact mem_Icc.mpr ⟨Nat.mul_pos W_pos (prod_pos fun i _ =>
      Nat.lcm_pos ((hs _ c).1 i) ((hs _ d).1 i)),Nat.le_floor (hm m _ a _ b)⟩
  refine le_trans (b := ∑ p ∈ P, E (g p)) ?_ ?_
  · unfold P
    rw [sum_product]
    exact sum_le_sum fun d hd => sum_le_sum fun e he' => hb m d hd e he'
  rw [← sum_fiberwise_of_maps_to maps (g := g)]
  refine sum_le_sum fun q _ => ?_
  have hc : #{p ∈ P | g p = q} ≤ τ (3*k) q :=
    (card_le_card (filter_subset_filter (fun p => g p = q) hsub)).trans
      (PairCount.fiber_card_le_tau hk (W N) W_pos S hs q)
  calc
    _ = ∑ _p ∈ P with g _p = q, E q :=
      sum_congr rfl fun p hp => congrArg E (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hn q)
