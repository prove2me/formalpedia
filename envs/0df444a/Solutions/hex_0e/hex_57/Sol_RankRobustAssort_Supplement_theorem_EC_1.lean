-- Prove2me | solution 1 for RankRobustAssort.Supplement.theorem_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:32:35.254587+00:00
-- url     : https://prove2.me/submissions/acba31e8-7566-47d3-9a0d-02d8ccfa0a22

import Mathlib
import Definitions.hex_60.hex_ee.Def_RankRobustAssort_Supplement_IsOptimalOO
import Definitions.hex_16.hex_3d.Def_RankRobustAssort_Supplement_SHatOO

open RankRobustAssort
open RankRobustAssort.Supplement

/-- **Theorem EC.1.** There exists an assortment `S ∈ Ŝ^OO` that is optimal for `(OO)`:
for every problem instance (revenues `0 = r₀ < r₁ < ⋯ < r_n`, any past assortments
`S₁,…,S_M ⊆ 𝒩₀`, normalized sales data `v`, radius `η ≥ 0`, `ℓ₁` or `ℓ∞` norm) whose consistent
set `𝒰` is nonempty, some `S ∈ Ŝ^OO` satisfies `max_{λ∈𝒰} ℛ^λ(S') ≤ max_{λ∈𝒰} ℛ^λ(S)` for every
`S' ∈ 𝒮`.

Sturt, arXiv:2112.05010v4, Theorem EC.1, p.ec55; `Ŝ^OO`, p.ec55; (OO), p.23.

Formalization Note: `𝒰 ≠ ∅` is the paper's standing assumption (p.8), taken as the hypothesis
`hU`; without it `bestCase` would be the junk value `sSup ∅ = 0` and every assortment optimal.
Optimality (`IsOptimalOO`) is against all assortments containing `0`. -/
theorem solution {n M : ℕ} (P : Problem n M) (hU : (consistentSet P).Nonempty) :
    ∃ S ∈ SHatOO P, IsOptimalOO P S := by
      classical
      have hrev : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (A : Finset (Fin (n+1))),
          revenue P.r lam A = ∑ σ, lam σ * ∑ j, (if IsTop σ A j then P.r j else 0) := by
        intro lam A
        unfold revenue choiceProb
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hR_top : ∀ (σ : Equiv.Perm (Fin (n+1))) (A : Finset (Fin (n+1))) t, IsTop σ A t →
          ∑ j, (if IsTop σ A j then P.r j else 0) = P.r t := by
        intro σ A t ht
        rw [Finset.sum_eq_single t]
        · simp [ht]
        · intro j _ hj
          rw [if_neg]
          intro hj'
          apply hj
          exact σ.injective (le_antisymm (hj'.2 t ht.1) (ht.2 j hj'.1))
        · intro h; exact absurd (Finset.mem_univ t) h
      have hR_bound : ∀ (σ : Equiv.Perm (Fin (n+1))) (A : Finset (Fin (n+1))),
          ∑ j, (if IsTop σ A j then P.r j else 0) ≤ ∑ j, |P.r j| := by
        intro σ A
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_abs_self _
        · exact abs_nonneg _
      have hbdd : ∀ A, BddAbove ((fun lam => revenue P.r lam A) '' consistentSet P) := by
        intro A
        refine ⟨∑ j, |P.r j|, ?_⟩
        rintro y ⟨lam, hlam, rfl⟩
        simp only
        rw [hrev]
        calc ∑ σ, lam σ * (∑ j, (if IsTop σ A j then P.r j else 0))
            ≤ ∑ σ, lam σ * ∑ j, |P.r j| :=
              Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hR_bound σ A) (hlam.1.1 σ)
          _ = ∑ j, |P.r j| := by rw [← Finset.sum_mul, hlam.1.2, one_mul]
      have hsort : ∀ f : Fin (n+1) → ℕ, Function.Injective f →
          ∃ τ : Equiv.Perm (Fin (n+1)), ∀ a b, τ a ≤ τ b ↔ f a ≤ f b := by
        intro f hf
        have hmono : StrictMono (f ∘ Tuple.sort f) :=
          (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
        refine ⟨(Tuple.sort f).symm, fun a b => ?_⟩
        rw [← hmono.le_iff_le]
        simp
      have hkey : ∀ S : Finset (Fin (n+1)), ∀ i i', i ∈ S → i' ∈ S → P.r i < P.r i' →
          (∀ m, i' ∈ P.S m → i ∈ P.S m) → bestCase P S ≤ bestCase P (S.erase i) := by
        intro S i i' hiS hi'S hr hM
        have hii' : i ≠ i' := fun h => by rw [h] at hr; exact lt_irrefl _ hr
        have hmove : ∀ σ : Equiv.Perm (Fin (n+1)), IsTop σ S i → ∃ τ : Equiv.Perm (Fin (n+1)),
            (∀ m j, IsTop τ (P.S m) j ↔ IsTop σ (P.S m) j) ∧ IsTop τ (S.erase i) i' := by
          intro σ hσ
          have hlt : ∀ x ∈ S, x ≠ i → (σ i : ℕ) < σ x := by
            intro x hx hxi
            have h1 : σ i ≤ σ x := hσ.2 x hx
            have h2 : σ i ≠ σ x := fun h => hxi (σ.injective h).symm
            exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mp h1) (fun h => h2 (Fin.ext h))
          have hlt' := hlt i' hi'S (Ne.symm hii')
          set key : Fin (n+1) → ℕ := fun j => if j = i' then 2 * (σ i : ℕ) + 1 else 2 * (σ j : ℕ)
            with hkeydef
          have hinj : Function.Injective key := by
            intro a b h
            simp only [hkeydef] at h
            split_ifs at h with ha hb hb
            · rw [ha, hb]
            · omega
            · omega
            · exact σ.injective (Fin.ext (by omega))
          obtain ⟨τ, hτ⟩ := hsort key hinj
          refine ⟨τ, fun m j => ?_, ?_⟩
          · constructor
            · rintro ⟨hj, h⟩
              refine ⟨hj, fun x hx => ?_⟩
              have := (hτ j x).1 (h x hx)
              rw [Fin.le_iff_val_le_val]
              simp only [hkeydef] at this
              split_ifs at this with h1 h2 h2
              · rw [h1, h2]
              · have hiS' : i ∈ P.S m := hM m (by rw [← h1]; exact hj)
                have := (hτ j i).1 (h i hiS')
                simp only [hkeydef, if_pos h1, if_neg hii'] at this
                omega
              · rw [h2]; omega
              · omega
            · rintro ⟨hj, h⟩
              refine ⟨hj, fun x hx => ?_⟩
              rw [hτ]
              have hjx := Fin.le_iff_val_le_val.mp (h x hx)
              simp only [hkeydef]
              split_ifs with h1 h2 h2
              · exact le_refl _
              · have := Fin.le_iff_val_le_val.mp (h i (hM m (by rw [← h1]; exact hj)))
                rw [h1] at this
                omega
              · have := Fin.le_iff_val_le_val.mp (h i (hM m (by rw [← h2]; exact hx)))
                omega
              · omega
          · refine ⟨Finset.mem_erase.mpr ⟨Ne.symm hii', hi'S⟩, fun x hx => ?_⟩
            rw [hτ]
            obtain ⟨hxi, hxS⟩ := Finset.mem_erase.mp hx
            have := hlt x hxS hxi
            simp only [hkeydef]
            split_ifs <;> omega
        let g : Equiv.Perm (Fin (n+1)) → Equiv.Perm (Fin (n+1)) := fun σ =>
          if h : IsTop σ S i then Classical.choose (hmove σ h) else σ
        have hg1 : ∀ σ m j, IsTop (g σ) (P.S m) j ↔ IsTop σ (P.S m) j := by
          intro σ m j
          simp only [g]
          split_ifs with h
          · exact (Classical.choose_spec (hmove σ h)).1 m j
          · rfl
        have hg2 : ∀ σ, ∑ j, (if IsTop σ S j then P.r j else 0) ≤
            ∑ j, (if IsTop (g σ) (S.erase i) j then P.r j else 0) := by
          intro σ
          by_cases h : IsTop σ S i
          · have hg : g σ = Classical.choose (hmove σ h) := dif_pos h
            rw [hR_top σ S i h, hR_top _ _ i' (hg ▸ (Classical.choose_spec (hmove σ h)).2)]
            exact hr.le
          · have hg : g σ = σ := dif_neg h
            rw [hg]
            obtain ⟨t, htS, ht⟩ := S.exists_min_image σ ⟨i, hiS⟩
            have htop : IsTop σ S t := ⟨htS, ht⟩
            have hti : t ≠ i := fun e => h (e ▸ htop)
            have htop' : IsTop σ (S.erase i) t :=
              ⟨Finset.mem_erase.mpr ⟨hti, htS⟩, fun x hx => ht x (Finset.mem_of_mem_erase hx)⟩
            rw [hR_top σ S t htop, hR_top σ _ t htop']
        let lam' : (Equiv.Perm (Fin (n+1)) → ℝ) → Equiv.Perm (Fin (n+1)) → ℝ :=
          fun lam τ => ∑ σ, if g σ = τ then lam σ else 0
        have hpush : ∀ lam (F : Equiv.Perm (Fin (n+1)) → ℝ),
            ∑ τ, lam' lam τ * F τ = ∑ σ, lam σ * F (g σ) := by
          intro lam F
          simp only [lam', Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [ite_mul]
        have hchoice : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) A j,
            choiceProb lam A j = ∑ σ, lam σ * (if IsTop σ A j then 1 else 0) := by
          intro lam A j
          unfold choiceProb
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp
        have hU' : ∀ lam ∈ consistentSet P, lam' lam ∈ consistentSet P := by
          rintro lam ⟨⟨hnn, hsum⟩, ε, hε, hcons⟩
          refine ⟨⟨fun τ => Finset.sum_nonneg fun σ _ => ?_, ?_⟩, ε, hε, fun m j hj => ?_⟩
          · split_ifs
            · exact hnn σ
            · exact le_refl 0
          · have := hpush lam (fun _ => 1)
            simp only [mul_one] at this
            rw [this, hsum]
          · rw [← hcons m j hj, hchoice, hchoice, hpush]
            simp only [hg1]
        unfold bestCase
        apply csSup_le (hU.image _)
        rintro y ⟨lam, hlam, rfl⟩
        refine le_trans ?_ (le_csSup (hbdd _) ⟨lam' lam, hU' lam hlam, rfl⟩)
        simp only
        rw [hrev, hrev, hpush lam (fun τ => ∑ j, if IsTop τ (S.erase i) j then P.r j else 0)]
        exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hg2 σ) (hlam.1.1 σ)
      have hex : ∃ S, IsOptimalOO P S := by
        obtain ⟨S, hS, hmax⟩ := (Finset.univ.filter (fun S : Finset (Fin (n+1)) => 0 ∈ S)).exists_max_image
          (bestCase P) ⟨{0}, by simp⟩
        exact ⟨S, (Finset.mem_filter.mp hS).2, fun S' h0 => hmax S' (by simp [h0])⟩
      obtain ⟨S, hS⟩ := hex
      suffices h : ∀ k, ∀ S : Finset (Fin (n+1)), S.card = k → IsOptimalOO P S →
          ∃ S ∈ SHatOO P, IsOptimalOO P S from h _ S rfl hS
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro S hk hS
      by_cases hH : S ∈ SHatOO P
      · exact ⟨S, hH, hS⟩
      · simp only [SHatOO, Set.mem_setOf_eq] at hH
        push_neg at hH
        obtain ⟨i', hi'S, i, hri, hrii', hMs, hiS⟩ := hH hS.1
        have hi0 : i ≠ 0 := fun h => by rw [h, P.r_zero] at hri; exact lt_irrefl _ hri
        have hM : ∀ m, i' ∈ P.S m → i ∈ P.S m := fun m hm => by
          have := hMs (show m ∈ Mset P i' by simp [Mset, hm])
          simpa [Mset] using this
        have hopt : IsOptimalOO P (S.erase i) :=
          ⟨Finset.mem_erase.mpr ⟨Ne.symm hi0, hS.1⟩,
            fun S' h0 => le_trans (hS.2 S' h0) (hkey S i i' hiS hi'S hrii' hM)⟩
        exact ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hiS) _ rfl hopt
