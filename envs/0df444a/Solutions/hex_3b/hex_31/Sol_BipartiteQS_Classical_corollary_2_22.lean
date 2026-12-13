-- Prove2me | solution 1 for BipartiteQS.Classical.corollary_2_22
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:41:35.88778+00:00
-- url     : https://prove2.me/submissions/bfd704d5-904c-468f-a253-84ea07bc49b1

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff
import Mathlib

set_option autoImplicit false
open BipartiteQS.Classical in
theorem c22_coset {n k : ℕ} (lam : Fin n → ℕ) (h : ∑ i, lam i = k) :
    cosetCount k lam = (Nat.multinomial Finset.univ lam : ℚ) := by
  unfold cosetCount
  have h1 := Nat.multinomial_spec Finset.univ lam
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin]
  rw [h] at h1
  rw [← h1, Nat.cast_mul, mul_comm, mul_div_assoc, div_self, mul_one]
  exact_mod_cast (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'

theorem c22_multi {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → ℕ) (lam : κ → ℕ) (e : ι ≃ κ)
    (h : ∀ i, F i = lam (e i)) :
    Nat.multinomial Finset.univ F = Nat.multinomial Finset.univ lam := by
  unfold Nat.multinomial
  rw [← e.sum_comp lam, ← e.prod_comp (fun i => (lam i).factorial)]
  simp only [h]

open BipartiteQS.Classical in
theorem c22_sorted {n : ℕ} {ι : Type} (F : ι → ℕ) (e : ι ≃ Fin n) :
    ∃ lam : Fin n → ℕ, Antitone lam ∧ IsRearrangement F lam := by
  let g : Fin n → ℕᵒᵈ := fun i => OrderDual.toDual (F (e.symm i))
  refine ⟨fun i => F (e.symm (Tuple.sort g i)), fun a b hab => ?_,
    e.trans (Tuple.sort g).symm, fun i => ?_⟩
  · exact (Tuple.monotone_sort g) hab
  · simp

open BipartiteQS.Classical in
theorem c22_unique {n : ℕ} {ι : Type} (F : ι → ℕ) (a b : Fin n → ℕ) (ha : Antitone a)
    (hb : Antitone b) (h1 : IsRearrangement F a) (h2 : IsRearrangement F b) : a = b := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have h : a ∘ (t.symm.trans s) = b := by
    ext i
    have := (hs (t.symm i)).symm.trans (ht (t.symm i))
    simpa using this
  have h2 := Tuple.unique_monotone (f := OrderDual.toDual ∘ a) (σ := t.symm.trans s)
    (τ := Equiv.refl _) (fun x y hxy => by
      change (a ∘ (t.symm.trans s)) y ≤ (a ∘ (t.symm.trans s)) x
      rw [h]; exact hb hxy) (fun x y hxy => ha hxy)
  have h3 : a ∘ (t.symm.trans s) = a := by
    ext i; exact congrArg OrderDual.ofDual (congrFun h2 i)
  rw [← h3, h]

theorem c22_string_prod {R : Type*} {β : Type} [Fintype β] [DecidableEq β] [CommMonoid R] {n : ℕ}
    (f : β → R) (x : Fin n → β) :
    ∏ k, f (x k) = ∏ j, f j ^ BipartiteQS.Classical.freq x j := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ x (fun k => f (x k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
  rfl

theorem c22_freq_sum {β : Type} [Fintype β] [DecidableEq β] {n : ℕ} (x : Fin n → β) :
    ∑ j, BipartiteQS.Classical.freq x j = n := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

open BipartiteQS.Classical in
theorem c22_card {β : Type} [Fintype β] [DecidableEq β] {n : ℕ} (t : β → ℕ)
    (ht : ∑ j, t j = n) : (typeClass n t).card = Nat.multinomial Finset.univ t := by
  classical
  have key : (∑ j : β, (MvPolynomial.X j : MvPolynomial β ℕ)) ^ n =
      ∑ x : Fin n → β, ∏ j : β, (MvPolynomial.X j) ^ freq x j := by
    have h1 : (∑ j : β, (MvPolynomial.X j : MvPolynomial β ℕ)) ^ n =
        ∏ _k : Fin n, ∑ j : β, (MvPolynomial.X j : MvPolynomial β ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ => c22_string_prod _ x
  have hind : ∀ k : β → ℕ, (Finsupp.equivFunOnFinite.symm t =
      Finsupp.indicator Finset.univ (fun i _ => k i)) ↔ t = k := by
    intro k
    rw [Finsupp.ext_iff, funext_iff]
    simp [Finsupp.indicator_apply]
  have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm t)) key
  rw [Finset.sum_pow_eq_sum_piAntidiag] at hc
  simp only [MvPolynomial.coeff_sum, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_prod_X_pow, hind, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  rw [if_pos (by rw [Finset.mem_piAntidiag]; exact ⟨ht, fun i _ => Finset.mem_univ i⟩)] at hc
  rw [Nat.cast_id] at hc
  rw [hc, Finset.sum_boole, Nat.cast_id]
  simp [typeClass, eq_comm]

open BipartiteQS.Classical in
theorem c22_fst {d k : ℕ} (x : Fin k → Fin d × Fin d) (a : Fin d) :
    freq (fun i => (x i).1) a = ∑ b, freq x (a, b) := by
  unfold freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (x i).2) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  simp only [Prod.ext_iff]

open BipartiteQS.Classical in
theorem c22_snd {d k : ℕ} (x : Fin k → Fin d × Fin d) (b : Fin d) :
    freq (fun i => (x i).2) b = ∑ a, freq x (a, b) := by
  unfold freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (x i).1) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  simp only [Prod.ext_iff, and_comm]

open BipartiteQS.Classical in
theorem c22_mem {d k : ℕ} (μ ν : Fin d → ℕ) (x : Fin k → Fin d × Fin d) :
    x ∈ stringProduct (typeClass k μ) (typeClass k ν) ↔
      (∀ a, ∑ b, freq x (a, b) = μ a) ∧ (∀ b, ∑ a, freq x (a, b) = ν b) := by
  simp only [← c22_fst, ← c22_snd]
  unfold stringProduct typeClass
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨congrFun h1, congrFun h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(fun i => (x i).1, fun i => (x i).2), ⟨funext h1, funext h2⟩, rfl⟩

open BipartiteQS.Classical in
theorem c22_prod_card {d k : ℕ} (S T : Finset (Fin k → Fin d)) :
    (stringProduct S T).card = S.card * T.card := by
  unfold stringProduct
  rw [Finset.card_image_of_injective, Finset.card_product]
  intro p q h
  have h' := fun i => Prod.ext_iff.1 (congrFun h i)
  exact Prod.ext (funext fun i => (h' i).1) (funext fun i => (h' i).2)

open BipartiteQS.Classical in
theorem solution {d k : ℕ} (μ ν : Fin d → ℕ) (hμ : Antitone μ) (hν : Antitone ν)
    (hμk : ∑ i, μ i = k) (hνk : ∑ j, ν j = k) :
    cosetCount k μ * cosetCount k ν =
      ∑ lam ∈ partitionsOf k (d * d), (hCoeff lam μ ν : ℚ) * cosetCount k lam := by
  classical
  have _ := hμ
  have _ := hν
  set P := stringProduct (typeClass k μ) (typeClass k ν) with hP
  set Φ := P.image freq with hΦ
  have hh : ∀ lam : Fin (d * d) → ℕ,
      hCoeff lam μ ν = (Φ.filter fun F => IsRearrangement F lam).card := by
    intro lam
    subst hμk
    unfold hCoeff
    congr!
  have hL : cosetCount k μ * cosetCount k ν = (P.card : ℚ) := by
    rw [c22_coset μ hμk, c22_coset ν hνk, hP, c22_prod_card, c22_card μ hμk, c22_card ν hνk,
      Nat.cast_mul]
  have hfib : P.card = ∑ F ∈ Φ, Nat.multinomial Finset.univ F := by
    rw [Finset.card_eq_sum_card_fiberwise (f := freq) (t := Φ)
      (fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hF
    rw [← c22_card (n := k) (freq y) (c22_freq_sum y)]
    congr 1
    ext x
    simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [hP, c22_mem] at hy ⊢
    rw [h]; exact hy
  rw [hL, hfib]
  have hR : ∀ lam ∈ partitionsOf k (d * d), (hCoeff lam μ ν : ℚ) * cosetCount k lam =
      ∑ F ∈ Φ, if IsRearrangement F lam then (Nat.multinomial Finset.univ F : ℚ) else 0 := by
    intro lam hl
    have hs : ∑ l, lam l = k := (Finset.mem_filter.1 hl).2.2
    rw [hh, c22_coset lam hs, ← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hF).2
    rw [c22_multi F lam e he]; simp
  rw [Finset.sum_congr rfl hR, Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hF
  obtain ⟨lam, ha, hr⟩ := c22_sorted (freq y) (finProdFinEquiv (m := d) (n := d))
  have hsum : ∑ l, lam l = k := by
    obtain ⟨e, he⟩ := hr
    rw [← c22_freq_sum y, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  rw [Finset.sum_eq_single lam, if_pos hr]
  · intro b hb hne
    rw [if_neg]
    exact fun h => hne (c22_unique _ b lam (Finset.mem_filter.1 hb).2.1 ha h hr)
  · intro hn
    refine absurd (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ha, hsum⟩) hn
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
