-- Prove2me | solution 1 for FunctionAlgebras.projections_determine
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:40:54.657537+00:00
-- url     : https://prove2.me/submissions/4bb56951-aa65-4c25-84f8-ca56c283736b

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof (Baker–Pixley 1975, Thm 2.1).
By symmetry it suffices to show `R ⊆ S`. Claim: for every finite `J ⊆ ι` and `x ∈ R` there is
`s ∈ S` agreeing with `x` on `J`. Induct on `|J|`. If `|J| ≤ d`, use the hypothesis on
projections. If `|J| > d`, choose distinct `t₀,…,t_d ∈ J`; by induction there is `sᵢ ∈ S`
agreeing with `x` on `J \ {tᵢ}`. Put `s = m(s₀,…,s_d)` coordinatewise; `s ∈ S` since `m ∈ C`
preserves `S`. For `j ∈ J`, at most one `i` has `tᵢ = j`, so all but at most one of the
`sᵢ j` equal `x j`, and the near-unanimity law gives `s j = x j`. Taking `J = univ` gives
`s = x`, so `x ∈ S`.
-/

section

universe u

open FunctionAlgebras

theorem nu_eq_of_forall_ne {A : Type u} {d : ℕ} {m : (Fin (d + 1) → A) → A}
    (hnu : IsNearUnanimity m) (v : Fin (d + 1) → A) (l : Fin (d + 1)) (a : A)
    (hv : ∀ i, i ≠ l → v i = a) : m v = a := by
  have : v = Function.update (fun _ => a) l (v l) := by
    funext i
    by_cases hi : i = l
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hv i hi
  rw [this]; exact hnu l a (v l)

theorem nu_extend {A : Type u} {ι : Type*} {d : ℕ} (m : (Fin (d + 1) → A) → A)
    (hnu : IsNearUnanimity m) (R S : Set (ι → A)) (hS : Preserves m S)
    (hproj : ∀ J : Finset ι, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j) :
    ∀ (k : ℕ) (J : Finset ι), J.card = k → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ x hx
  by_cases hk : k ≤ d
  · exact hproj J (hJ ▸ hk) x hx
  push Not at hk
  obtain ⟨T, hTJ, hTcard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ J.card by omega)
  let t : Fin (d + 1) → ι := fun i => ((T.equivFinOfCardEq hTcard).symm i : ι)
  have ht_inj : Function.Injective t := by
    intro a b hab
    exact (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext hab)
  have htJ : ∀ i, t i ∈ J := fun i => hTJ ((T.equivFinOfCardEq hTcard).symm i).2
  have hs : ∀ i, ∃ s ∈ S, ∀ j ∈ J.erase (t i), s j = x j := by
    intro i
    have hc : (J.erase (t i)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (htJ i), hJ]
    exact ih (k - 1) (by omega) _ hc x hx
  choose s hsS hsx using hs
  refine ⟨fun j => m (fun i => s i j), hS s hsS, ?_⟩
  intro j hj
  by_cases hex : ∃ l, t l = j
  · obtain ⟨l, hl⟩ := hex
    apply nu_eq_of_forall_ne hnu _ l
    intro i hi
    apply hsx i j
    refine Finset.mem_erase.mpr ⟨?_, hj⟩
    intro h
    exact hi (ht_inj (h.symm.trans hl.symm))
  · push Not at hex
    apply nu_eq_of_forall_ne hnu _ 0
    intro i _
    exact hsx i j (Finset.mem_erase.mpr ⟨fun h => hex i h.symm, hj⟩)

theorem nu_subset {A : Type u} {ι : Type*} [Finite ι] {d : ℕ} (m : (Fin (d + 1) → A) → A)
    (hnu : IsNearUnanimity m) (R S : Set (ι → A)) (hS : Preserves m S)
    (hproj : ∀ J : Finset ι, J.card ≤ d →
      (fun x : ι → A => fun j : J => x j) '' R = (fun x : ι → A => fun j : J => x j) '' S) :
    R ⊆ S := by
  classical
  have := Fintype.ofFinite ι
  intro x hx
  have hp : ∀ J : Finset ι, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
    intro J hJ y hy
    have hmem : (fun j : J => y j) ∈ (fun x : ι → A => fun j : J => x j) '' S := by
      rw [← hproj J hJ]; exact ⟨y, hy, rfl⟩
    obtain ⟨s, hsS, hse⟩ := hmem
    exact ⟨s, hsS, fun j hj => congrFun hse ⟨j, hj⟩⟩
  obtain ⟨s, hsS, hse⟩ := nu_extend m hnu R S hS hp _ Finset.univ rfl x hx
  have : s = x := funext fun j => hse j (Finset.mem_univ j)
  exact this ▸ hsS

theorem solution {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C) {d : ℕ}
    (hd : 2 ≤ d) (m : (Fin (d + 1) → A) → A) (hm : m ∈ C (d + 1)) (hnu : IsNearUnanimity m)
    {ι : Type*} [Finite ι] (R S : Set (ι → A))
    (hR : ∀ (n : ℕ), ∀ f ∈ C n, Preserves f R) (hS : ∀ (n : ℕ), ∀ f ∈ C n, Preserves f S)
    (hproj : ∀ J : Finset ι, J.card ≤ d →
      (fun x : ι → A => fun j : J => x j) '' R = (fun x : ι → A => fun j : J => x j) '' S) :
    R = S :=
  Set.Subset.antisymm (nu_subset m hnu R S (hS _ m hm) hproj)
    (nu_subset m hnu S R (hR _ m hm) fun J hJ => (hproj J hJ).symm)

end
