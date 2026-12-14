-- Prove2me | solution 1 for BBAbelianDecomp.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:21:03.054454+00:00
-- url     : https://prove2.me/submissions/6be05494-9cf6-43fe-9b46-743e820704fb

import Mathlib
import Definitions.hex_b5.hex_f7.Def_BBAbelianDecomp_Basic

open BBAbelianDecomp

namespace P2M_2790ad0a

/-- Analytic lemma: the sum of `p^{-j}` over any finite set of primes is `< 2^{-(j-1)}` for
`j ≥ 2`. -/
lemma prime_sum_lt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (j : ℕ) (hj : 2 ≤ j) :
    ∑ p ∈ S, ((1:ℝ) / p) ^ j < (1 / 2 : ℝ) ^ (j - 1) := by
  have hodd : ∀ p ∈ S.erase 2, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := hS p hp.2
    have h1 := hpp.two_le
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp.1
    · omega
  obtain ⟨M, hle⟩ : ∃ M : ℕ, ∀ p ∈ S.erase 2, p ≤ M :=
    ⟨S.sup id, fun p hp => Finset.le_sup (f := id) (Finset.mem_of_mem_erase hp)⟩
  have hterm : ∀ k : ℕ, ((1:ℝ) / (2 * (k:ℝ) + 3)) ^ j
      ≤ (1/2:ℝ)^j * (1/((k:ℝ)+1) - 1/(((k+1 : ℕ) : ℝ)+1)) := by
    intro k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e : ((1:ℝ) / (2 * (k:ℝ) + 3)) ^ j = (1/2:ℝ)^j * ((2:ℝ) / (2 * (k:ℝ) + 3)) ^ j := by
      rw [← mul_pow]; congr 1; field_simp
    have h0 : (0:ℝ) ≤ (2:ℝ) / (2 * (k:ℝ) + 3) := by positivity
    have h1 : (2:ℝ) / (2 * (k:ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ((2:ℝ) / (2 * (k:ℝ) + 3)) ^ j ≤ ((2:ℝ) / (2 * (k:ℝ) + 3)) ^ 2 :=
      pow_le_pow_of_le_one h0 h1 hj
    have h3 : ((2:ℝ) / (2 * (k:ℝ) + 3)) ^ 2 ≤ 1/((k:ℝ)+1) - 1/(((k+1 : ℕ) : ℝ)+1) := by
      push_cast
      rw [div_pow, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [e]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  have hkey : ∑ p ∈ S.erase 2, ((1:ℝ) / p) ^ j
      ≤ (1/2:ℝ)^j * (1/(((0:ℕ):ℝ)+1) - 1/((M:ℝ)+1)) := by
    have e1 : ∑ p ∈ S.erase 2, ((1:ℝ) / p) ^ j
        = ∑ k ∈ (S.erase 2).image (fun p : ℕ => ((p - 3) / 2 : ℕ)), ((1:ℝ) / (2 * ((k : ℕ) : ℝ) + 3)) ^ j := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hp3, hp2⟩ := hodd p hp
        have h' : 2 * ((p - 3) / 2) + 3 = p := by omega
        have h'' : (p:ℝ) = 2 * (((p - 3) / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast h'.symm
        rw [h'']
      · intro x hx y hy hxy
        obtain ⟨hx3, hx2⟩ := hodd x hx
        obtain ⟨hy3, hy2⟩ := hodd y hy
        have hxy' : (x - 3) / 2 = (y - 3) / 2 := hxy
        omega
    rw [e1]
    calc ∑ k ∈ (S.erase 2).image (fun p : ℕ => ((p - 3) / 2 : ℕ)), ((1:ℝ) / (2 * ((k : ℕ) : ℝ) + 3)) ^ j
        ≤ ∑ k ∈ Finset.range M, ((1:ℝ) / (2 * (k:ℝ) + 3)) ^ j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rw [Finset.mem_image] at hk
            obtain ⟨p, hp, rfl⟩ := hk
            obtain ⟨hp3, hp2⟩ := hodd p hp
            have hpM := hle p hp
            rw [Finset.mem_range]; omega
          · intros; positivity
      _ ≤ ∑ k ∈ Finset.range M, (1/2:ℝ)^j * (1/((k:ℝ)+1) - 1/(((k+1 : ℕ) : ℝ)+1)) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = (1/2:ℝ)^j * (1/(((0:ℕ):ℝ)+1) - 1/((M:ℝ)+1)) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_range_sub' (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) M
  have hkey' : ∑ p ∈ S.erase 2, ((1:ℝ) / p) ^ j < (1/2:ℝ)^j := by
    have hpos : (0:ℝ) < (1/2:ℝ)^j * (1/((M:ℝ)+1)) := by positivity
    have : (1/2:ℝ)^j * (1/(((0:ℕ):ℝ)+1) - 1/((M:ℝ)+1))
        = (1/2:ℝ)^j - (1/2:ℝ)^j * (1/((M:ℝ)+1)) := by
      push_cast; ring
    linarith
  have h2 : ∑ p ∈ S, ((1:ℝ) / p) ^ j ≤ (1/2:ℝ)^j + ∑ p ∈ S.erase 2, ((1:ℝ) / p) ^ j := by
    by_cases h : 2 ∈ S
    · rw [← Finset.add_sum_erase S _ h]; norm_num
    · rw [Finset.erase_eq_of_notMem h]
      have : (0:ℝ) ≤ (1/2)^j := by positivity
      linarith
  have h3 : (1 / 2 : ℝ) ^ (j - 1) = 2 * (1/2:ℝ)^j := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  linarith

/-- A proper subgroup of a finite abelian group is killed by a nonzero hom to `ZMod p`. -/
lemma exists_hom_of_ne_top {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    (hH : H ≠ ⊤) : ∃ p : ℕ, p.Prime ∧ ∃ φ : G →+ ZMod p, φ ≠ 0 ∧ ∀ h ∈ H, φ h = 0 := by
  classical
  have hnt : Nontrivial (G ⧸ H) := QuotientAddGroup.nontrivial_iff.mpr hH
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (G ⧸ H)
  obtain ⟨a, ha⟩ := exists_ne (0 : G ⧸ H)
  have hex : ∃ i, (e a) i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply ha
    have h0 : e a = 0 := by
      ext i
      simpa using hcon i
    simpa using congrArg e.symm h0
  obtain ⟨i₀, -⟩ := hex
  have hn1 : n i₀ ≠ 1 := by have := hn i₀; omega
  have hp : (n i₀).minFac.Prime := Nat.minFac_prime hn1
  have hdvd : (n i₀).minFac ∣ n i₀ := Nat.minFac_dvd _
  haveI : Fact (n i₀).minFac.Prime := ⟨hp⟩
  let φ : G →+ ZMod (n i₀).minFac := AddMonoidHom.mk'
    (fun x => ZMod.castHom hdvd (ZMod (n i₀).minFac) ((e (QuotientAddGroup.mk x : G ⧸ H)) i₀))
    (by intro a b; simp [ZMod.cast_add hdvd])
  refine ⟨(n i₀).minFac, hp, φ, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx⟩ :=
      QuotientAddGroup.mk_surjective (s := H) (e.symm (DirectSum.of (fun i => ZMod (n i)) i₀ 1))
    have h1 : φ x = 0 := by simp [h0]
    simp [φ, hx, ZMod.cast_one hdvd] at h1
  · intro h hh
    have h0 : (QuotientAddGroup.mk h : G ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    simp [φ, h0]

open Classical in
/-- The kernel of a nonzero hom to `ZMod p` has index `p`. -/
lemma card_ker_mul {G : Type*} [AddCommGroup G] [Fintype G] (p : ℕ) [hp : Fact p.Prime]
    (φ : G →+ ZMod p) (hφ : φ ≠ 0) :
    (Finset.univ.filter (fun x => φ x = 0)).card * p = Fintype.card G := by
  have h1 : (Finset.univ.filter (fun x => φ x = 0)).card = Nat.card φ.ker := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [AddMonoidHom.mem_ker]))
  have h2 : φ.ker.index = p := by
    rw [AddSubgroup.index_ker]
    have hr : φ.range = ⊤ := by
      have hcard : Fact (Nat.card (ZMod p)).Prime := by rw [Nat.card_zmod]; exact hp
      rcases φ.range.eq_bot_or_eq_top_of_prime_card with h | h
      · exfalso; apply hφ; ext x
        have : φ x ∈ φ.range := AddMonoidHom.mem_range.mpr ⟨x, rfl⟩
        rw [h, AddSubgroup.mem_bot] at this
        simpa using this
      · exact h
    rw [hr, AddSubgroup.card_top, Nat.card_zmod]
  rw [h1]
  calc Nat.card φ.ker * p = Nat.card φ.ker * φ.ker.index := by rw [h2]
    _ = Nat.card G := by rw [AddSubgroup.card_mul_index]
    _ = Fintype.card G := Nat.card_eq_fintype_card

open Classical in
/-- Bad tuples for a fixed prime. -/
lemma card_bad_le {G : Type*} [AddCommGroup G] [Fintype G] (p : ℕ) [hp : Fact p.Prime]
    {r : ℕ} (s : Fin r → G) (hs : AddSubgroup.closure (Set.range s) = ⊤) (q : ℕ) :
    (Finset.univ.filter (fun g : Fin q → G =>
      ∃ φ : G →+ ZMod p, φ ≠ 0 ∧ ∀ i, φ (g i) = 0)).card * p ^ q
        ≤ p ^ r * Fintype.card G ^ q := by
  letI : Fintype (G →+ ZMod p) :=
    Fintype.ofInjective (fun φ : G →+ ZMod p => (φ : G → ZMod p)) DFunLike.coe_injective
  have hhom : Fintype.card (G →+ ZMod p) ≤ p ^ r := by
    have hinj : Function.Injective (fun φ : G →+ ZMod p => fun i => φ (s i)) := by
      intro φ ψ h
      apply AddMonoidHom.eq_of_eqOn_dense hs
      rintro x ⟨i, rfl⟩
      exact congrFun h i
    have := Fintype.card_le_of_injective _ hinj
    simpa [ZMod.card] using this
  have hsub : (Finset.univ.filter (fun g : Fin q → G =>
      ∃ φ : G →+ ZMod p, φ ≠ 0 ∧ ∀ i, φ (g i) = 0)) ⊆
      (Finset.univ.filter (fun φ : G →+ ZMod p => φ ≠ 0)).biUnion
        (fun φ => Fintype.piFinset (fun _ : Fin q => Finset.univ.filter (fun x => φ x = 0))) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨φ, hφ, hg⟩ := hg
    rw [Finset.mem_biUnion]
    refine ⟨φ, by simp [hφ], ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp [hg i]
  calc _ ≤ ((Finset.univ.filter (fun φ : G →+ ZMod p => φ ≠ 0)).biUnion
        (fun φ => Fintype.piFinset
          (fun _ : Fin q => Finset.univ.filter (fun x => φ x = 0)))).card * p ^ q :=
        by
          apply Nat.mul_le_mul _ le_rfl
          convert Finset.card_le_card hsub
    _ ≤ (∑ φ ∈ Finset.univ.filter (fun φ : G →+ ZMod p => φ ≠ 0),
          (Finset.univ.filter (fun x => φ x = 0)).card ^ q) * p ^ q := by
        apply Nat.mul_le_mul _ le_rfl
        refine (Finset.card_biUnion_le).trans ?_
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro φ _
        rw [Fintype.card_piFinset]
        simp
    _ = ∑ φ ∈ Finset.univ.filter (fun φ : G →+ ZMod p => φ ≠ 0), Fintype.card G ^ q := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro φ hφ
        rw [← mul_pow, card_ker_mul p φ (Finset.mem_filter.mp hφ).2]
    _ ≤ ∑ φ : G →+ ZMod p, Fintype.card G ^ q :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Fintype.card (G →+ ZMod p) * Fintype.card G ^ q := by simp
    _ ≤ p ^ r * Fintype.card G ^ q := Nat.mul_le_mul hhom le_rfl

end P2M_2790ad0a

open Classical in
theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (j : ℕ) (hj : 1 ≤ j) :
    let q := minGens G + j
    let Pj : ℝ := ((Finset.univ.filter fun g : Fin q → G =>
        AddSubgroup.closure (Set.range g) = ⊤).card : ℝ) / (Fintype.card G : ℝ) ^ q
    1 - (2 : ℝ) ^ (-((j : ℤ) - 1)) < Pj ∧ 1 - Pj < (2 : ℝ) ^ (-((j : ℤ) - 1)) := by
  intro q Pj
  suffices h : 1 - Pj < (2 : ℝ) ^ (-((j : ℤ) - 1)) by constructor <;> linarith
  -- a minimal generating tuple
  have hne : {k | ∃ s : Fin k → G, AddSubgroup.closure (Set.range s) = ⊤}.Nonempty := by
    refine ⟨Fintype.card G, (Fintype.equivFin G).symm, ?_⟩
    rw [Equiv.range_eq_univ]
    exact AddSubgroup.closure_univ
  obtain ⟨s, hs⟩ : ∃ s : Fin (minGens G) → G, AddSubgroup.closure (Set.range s) = ⊤ :=
    Nat.sInf_mem hne
  have hzpow : (2 : ℝ) ^ (-((j : ℤ) - 1)) = (1 / 2 : ℝ) ^ (j - 1) := by
    have : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
    rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hzpow]
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · -- j = 1: positivity
    have hj1' : j = 1 := by omega
    have hpos : 0 < Pj := by
      apply div_pos _ (pow_pos hGpos _)
      have : (Finset.univ.filter fun g : Fin q → G =>
          AddSubgroup.closure (Set.range g) = ⊤).Nonempty := by
        refine ⟨fun i => if h : (i : ℕ) < minGens G then s ⟨i, h⟩ else 0, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_top_iff, ← hs]
        apply AddSubgroup.closure_mono
        rintro x ⟨i, rfl⟩
        refine ⟨Fin.castAdd j i, ?_⟩
        simp
      exact_mod_cast this.card_pos
    rw [hj1']; simp; linarith
  · -- j ≥ 2: union bound
    set N := Fintype.card G with hN
    set S := (Finset.range (N + 1)).filter Nat.Prime with hS
    let T : ℕ → Finset (Fin q → G) := fun p => Finset.univ.filter (fun g : Fin q → G =>
      ∃ φ : G →+ ZMod p, φ ≠ 0 ∧ ∀ i, φ (g i) = 0)
    set Bad := Finset.univ.filter
      (fun g : Fin q → G => ¬ AddSubgroup.closure (Set.range g) = ⊤) with hBad
    have hsub : Bad ⊆ S.biUnion T := by
      intro g hg
      simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨p, hp, φ, hφ, hker⟩ := P2M_2790ad0a.exists_hom_of_ne_top _ hg
      have : Fact p.Prime := ⟨hp⟩
      have hpN : p ≤ N := by
        have := P2M_2790ad0a.card_ker_mul p φ hφ
        have h0 : 0 < (Finset.univ.filter (fun x => φ x = 0)).card :=
          Finset.card_pos.mpr ⟨0, by simp⟩
        nlinarith
      rw [Finset.mem_biUnion]
      refine ⟨p, ?_, ?_⟩
      · simp only [hS, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨φ, hφ, fun i => hker _ (AddSubgroup.subset_closure ⟨i, rfl⟩)⟩
    have hcardT : ∀ p ∈ S, ((T p).card : ℝ) ≤ (N : ℝ) ^ q * ((1 : ℝ) / p) ^ j := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hpp⟩
      have h := P2M_2790ad0a.card_bad_le p s hs q
      have h' : ((T p).card : ℝ) * (p : ℝ) ^ q ≤ (p : ℝ) ^ (minGens G) * (N : ℝ) ^ q := by
        exact_mod_cast h
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have : (N : ℝ) ^ q * ((1 : ℝ) / p) ^ j
          = (p : ℝ) ^ (minGens G) * (N : ℝ) ^ q / (p : ℝ) ^ q := by
        simp only [q]
        rw [one_div, inv_pow, pow_add]
        field_simp
        ring
      rw [this, le_div_iff₀ (pow_pos hp0 _)]
      exact h'
    have hBadle : (Bad.card : ℝ) ≤ (N : ℝ) ^ q * ∑ p ∈ S, ((1 : ℝ) / p) ^ j := by
      calc (Bad.card : ℝ) ≤ ((S.biUnion T).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ p ∈ S, ((T p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ p ∈ S, (N : ℝ) ^ q * ((1 : ℝ) / p) ^ j := Finset.sum_le_sum hcardT
        _ = (N : ℝ) ^ q * ∑ p ∈ S, ((1 : ℝ) / p) ^ j := by rw [Finset.mul_sum]
    have hsplit : (Finset.univ.filter fun g : Fin q → G =>
        AddSubgroup.closure (Set.range g) = ⊤).card + Bad.card = N ^ q := by
      rw [hBad, Finset.card_filter_add_card_filter_not]
      simp [hN]
    have hNq : (0:ℝ) < (N:ℝ) ^ q := pow_pos hGpos q
    have h1P : 1 - Pj = (Bad.card : ℝ) / (N : ℝ) ^ q := by
      have hsplitR : ((Finset.univ.filter fun g : Fin q → G =>
          AddSubgroup.closure (Set.range g) = ⊤).card : ℝ) + (Bad.card : ℝ) = (N : ℝ) ^ q := by
        exact_mod_cast hsplit
      simp only [Pj]
      rw [eq_div_iff hNq.ne', sub_mul, div_mul_cancel₀ _ hNq.ne']
      linarith
    have hprime := P2M_2790ad0a.prime_sum_lt S (fun p hp => (Finset.mem_filter.mp hp).2) j hj2
    rw [h1P]
    calc (Bad.card : ℝ) / (N : ℝ) ^ q ≤ ∑ p ∈ S, ((1 : ℝ) / p) ^ j := by
          rw [div_le_iff₀ hNq]; linarith [hBadle]
      _ < (1/2:ℝ)^(j-1) := hprime
