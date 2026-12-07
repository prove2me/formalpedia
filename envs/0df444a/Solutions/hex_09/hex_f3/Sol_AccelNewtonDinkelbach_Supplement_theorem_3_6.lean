-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:46:44.392316+00:00
-- url     : https://prove2.me/submissions/12f5b550-88b5-43a1-a8f1-1d559f4794e9

import Mathlib
import Definitions.hex_d8.hex_07.Def_AccelNewtonDinkelbach_IsRun
import Definitions.hex_ea.hex_8f.Def_AccelNewtonDinkelbach_LookAheadStep

namespace AccelNewtonDinkelbach.Supplement

open scoped BigOperators

set_option autoImplicit false

/-- **Theorem 3.6 (Algorithm 1 takes `O(m log m)` iterations on linear fractional combinatorial
optimization).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Theorem 3.6, p.9: "Algorithm 1 converges in
O(m log m) iterations for linear fractional combinatorial optimization problems."

The setting is §3.1, p.9 (problem (1) of p.1 with `D ⊆ {0,1}^m`): a nonempty `D ⊆ {0,1}^m` and
`c, d ∈ ℝ^m` with `d⊤x > 0` for every `x ∈ D`, and the parametric function
`f(δ) = min_{x∈D} (c − δd)⊤x` of (2). There are absolute constants `C > 0` and `m₀` such that for
every `m ≥ m₀`, every such instance and every run `δ(1), …, δ(N)` of Algorithm 1 on `f`, the number
of iterates satisfies `N ≤ C · m log m`.

**Formalization Note**
1. `O(m log m)` is read with its definition: `∃ C > 0, ∃ m₀`, both chosen before every
   instance, with the bound for all `m ≥ m₀`. The logarithm is `Real.log`; the paper's `log₂`
   (p.6) changes only `C`.
2. `f δ` is given as the least element of `{(c − δd)⊤x : x ∈ D}` (the paper's `min`; `D` is
   finite and nonempty, so it exists). `f` is finite, so its effective domain is all of `ℝ`
   (`dom = Set.univ`) and it is concave.
3. Runs are the published base definitions: `IsRun (LookAheadStep univ f) univ f δ g N` is a
   (prefix of an) execution of Algorithm 1 from any admissible start `δ(1)`, `g(1) ∈ ∂f(δ(1))`,
   `f(δ(1)) ≤ 0`, `g(1) < 0`, with arbitrary supergradient answers at every oracle call. The
   paper's oracle answers come from a linear optimization oracle over `D`; those answers are
   supergradients, so the Lean covers them. Bounding the length of every prefix asserts
   termination within the bound. Iterates are 1-indexed. -/
theorem theorem_3_6_p2o_stage3 :
    ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ D : Set (Fin m → ℝ), D.Nonempty → (∀ x ∈ D, ∀ i, x i = 0 ∨ x i = 1) →
      ∀ c d : Fin m → ℝ, (∀ x ∈ D, 0 < ∑ i, d i * x i) →
      ∀ f : ℝ → ℝ, (∀ δ : ℝ, IsLeast ((fun x => ∑ i, (c i - δ * d i) * x i) '' D) (f δ)) →
      ∀ (δ g : ℕ → ℝ) (N : ℕ),
        AccelNewtonDinkelbach.IsRun (AccelNewtonDinkelbach.LookAheadStep Set.univ f) Set.univ f
          δ g N →
        (N : ℝ) ≤ C * ((m : ℝ) * Real.log m) := by
          have partA : ∀ m q : ℕ, 3 ≤ m → (2:ℝ)^q ≤ ((q:ℝ)+1)^m →
              (2 * (q:ℝ) + 2) ≤ 10 * ((m:ℝ) * Real.log m) := by
            intro m q hm hq
            have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
            have hmpos : (0:ℝ) < m := by linarith
            have hlog3 : 1 < Real.log 3 := by
              rw [Real.lt_log_iff_exp_lt (by norm_num)]
              have := Real.exp_one_lt_d9; linarith
            have hlogm : 1 < Real.log m := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hm')
            have hP : 3 ≤ (m:ℝ) * Real.log m := by nlinarith
            have h1 : (q:ℝ) * Real.log 2 ≤ m * Real.log ((q:ℝ)+1) := by
              have := Real.log_le_log (by positivity) hq
              rwa [Real.log_pow, Real.log_pow] at this
            have hz : ∀ z : ℝ, 0 < z → Real.log z ≤ z * Real.exp (-1) := by
              intro z hz
              have h := Real.log_le_sub_one_of_pos (mul_pos hz (Real.exp_pos (-1)))
              rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at h
              linarith
            have h2 : Real.log ((q:ℝ)+1) ≤ Real.log m + ((q:ℝ)+1)/m * Real.exp (-1) := by
              have hq1 : (0:ℝ) < (q:ℝ)+1 := by positivity
              have e : Real.log ((q:ℝ)+1) = Real.log m + Real.log (((q:ℝ)+1)/m) := by
                rw [← Real.log_mul hmpos.ne' (by positivity)]
                congr 1; field_simp
              have := hz (((q:ℝ)+1)/m) (by positivity)
              linarith
            have h3 : (m:ℝ) * Real.log ((q:ℝ)+1) ≤ m * Real.log m + ((q:ℝ)+1) * Real.exp (-1) := by
              have := mul_le_mul_of_nonneg_left h2 hmpos.le
              have e2 : (m:ℝ) * (((q:ℝ)+1)/m * Real.exp (-1)) = ((q:ℝ)+1) * Real.exp (-1) := by
                field_simp
              nlinarith
            have hl2 := Real.log_two_gt_d9
            have he := Real.exp_neg_one_lt_d9
            have hq0 : (0:ℝ) ≤ q := by positivity
            nlinarith

          have partB : ∀ (m q : ℕ) (x : ℕ → Fin m → ℝ), (∀ k i, x k i = 0 ∨ x k i = 1) →
              ∀ (c' : Fin m → ℝ) (a : ℕ → ℝ), (∀ k, a k = ∑ i, c' i * x k i) →
              (∀ k, k < q → 0 < a k) → (∀ k, k + 1 < q → a (k+1) ≤ a k / 2) →
              (2:ℝ)^q ≤ ((q:ℝ)+1)^m := by
            intro m q x hx c' a ha hpos hhalf
            -- tail bound
            have tail : ∀ k n, k + n < q → ∑ j ∈ Finset.range n, a (k+1+j) + a (k+n) ≤ a k := by
              intro k n
              induction n with
              | zero => intro _; simp
              | succ n ih =>
                intro hkn
                have h1 := ih (by omega)
                have h2 := hhalf (k+n) (by omega)
                rw [Finset.sum_range_succ]
                have e : k + 1 + n = k + (n+1) := by omega
                rw [e]
                have e2 : k + n + 1 = k + (n+1) := by omega
                rw [e2] at h2
                linarith
            have tail' : ∀ k, k < q → ∑ j ∈ Finset.Ico (k+1) q, a j < a k := by
              intro k hk
              rw [Finset.sum_Ico_eq_sum_range]
              have h1 := tail k (q - (k+1)) (by omega)
              have h2 := hpos (k + (q - (k+1))) (by omega)
              linarith
            have nonneg : ∀ k (S : Finset ℕ), S ⊆ Finset.Ico k q → 0 ≤ ∑ j ∈ S, a j := by
              intro k S hS
              apply Finset.sum_nonneg
              intro j hj
              have := Finset.mem_Ico.mp (hS hj)
              exact (hpos j this.2).le
            have bound : ∀ k (S : Finset ℕ), S ⊆ Finset.Ico (k+1) q → k < q → ∑ j ∈ S, a j < a k := by
              intro k S hS hk
              refine lt_of_le_of_lt ?_ (tail' k hk)
              apply Finset.sum_le_sum_of_subset_of_nonneg hS
              intro j hj _
              exact (hpos j (Finset.mem_Ico.mp hj).2).le
            have inj : ∀ n k, k + n = q → ∀ S T : Finset ℕ, S ⊆ Finset.Ico k q → T ⊆ Finset.Ico k q →
                ∑ j ∈ S, a j = ∑ j ∈ T, a j → S = T := by
              intro n
              induction n with
              | zero =>
                intro k hk S T hS hT _
                have : Finset.Ico k q = ∅ := by simp; omega
                rw [this] at hS hT
                rw [Finset.subset_empty.mp hS, Finset.subset_empty.mp hT]
              | succ n ih =>
                intro k hk S T hS hT hST
                have hS' : S.erase k ⊆ Finset.Ico (k+1) q := by
                  intro j hj
                  have h1 := Finset.ne_of_mem_erase hj
                  have h2 := Finset.mem_Ico.mp (hS (Finset.mem_of_mem_erase hj))
                  exact Finset.mem_Ico.mpr ⟨by omega, h2.2⟩
                have hT' : T.erase k ⊆ Finset.Ico (k+1) q := by
                  intro j hj
                  have h1 := Finset.ne_of_mem_erase hj
                  have h2 := Finset.mem_Ico.mp (hT (Finset.mem_of_mem_erase hj))
                  exact Finset.mem_Ico.mpr ⟨by omega, h2.2⟩
                have hkq : k < q := by omega
                have ih' := ih (k+1) (by omega)
                by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T
                · rw [← Finset.add_sum_erase S a hkS, ← Finset.add_sum_erase T a hkT] at hST
                  have := ih' _ _ hS' hT' (by linarith)
                  rw [← Finset.insert_erase hkS, ← Finset.insert_erase hkT, this]
                · rw [← Finset.add_sum_erase S a hkS] at hST
                  rw [Finset.erase_eq_of_notMem hkT] at hT'
                  have h1 := bound k T hT' hkq
                  have h2 := nonneg (k+1) _ hS'
                  linarith
                · rw [← Finset.add_sum_erase T a hkT] at hST
                  rw [Finset.erase_eq_of_notMem hkS] at hS'
                  have h1 := bound k S hS' hkq
                  have h2 := nonneg (k+1) _ hT'
                  linarith
                · rw [Finset.erase_eq_of_notMem hkS] at hS'
                  rw [Finset.erase_eq_of_notMem hkT] at hT'
                  exact ih' _ _ hS' hT' hST
            -- the vector map
            let v : Finset ℕ → Fin m → ℝ := fun S i => ∑ k ∈ S, x k i
            have hv : ∀ S, ∑ i, c' i * v S i = ∑ k ∈ S, a k := by
              intro S
              simp only [v, ha, Finset.mul_sum]
              exact Finset.sum_comm
            have hvnat : ∀ i (S : Finset ℕ), ∃ n : ℕ, n ≤ S.card ∧ v S i = n := by
              intro i S
              induction S using Finset.induction_on with
              | empty => exact ⟨0, by simp, by simp [v]⟩
              | insert k S hk ih =>
                obtain ⟨n, hn, hnv⟩ := ih
                simp only [v] at hnv ⊢
                rw [Finset.sum_insert hk, hnv, Finset.card_insert_of_notMem hk]
                rcases hx k i with h | h
                · exact ⟨n, by omega, by rw [h]; simp⟩
                · exact ⟨n+1, by omega, by rw [h]; push_cast; ring⟩
            let t : Finset (Fin m → ℝ) := Fintype.piFinset (fun _ => (Finset.range (q+1)).image (fun n : ℕ => (n:ℝ)))
            have hmaps : Set.MapsTo v ((Finset.range q).powerset : Set (Finset ℕ)) (t : Set (Fin m → ℝ)) := by
              intro S hS
              simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS
              rw [Finset.mem_coe, Fintype.mem_piFinset]
              intro i
              obtain ⟨n, hn, hnv⟩ := hvnat i S
              have := Finset.card_le_card hS
              rw [Finset.card_range] at this
              rw [Finset.mem_image]
              exact ⟨n, Finset.mem_range.mpr (by omega), hnv.symm⟩
            have hinj : Set.InjOn v ((Finset.range q).powerset : Set (Finset ℕ)) := by
              intro S hS T hT hST
              simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS hT
              have h1 : ∑ k ∈ S, a k = ∑ k ∈ T, a k := by rw [← hv, ← hv, hST]
              have e : Finset.Ico 0 q = Finset.range q := by ext; simp
              exact inj q 0 (by omega) S T (by rw [e]; exact hS) (by rw [e]; exact hT) h1
            have hcard := Finset.card_le_card_of_injOn v hmaps hinj
            rw [Finset.card_powerset, Finset.card_range] at hcard
            have ht : t.card = (q+1)^m := by
              simp only [t, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
            rw [ht] at hcard
            exact_mod_cast hcard

          have partC : ∀ (m : ℕ) (D : Set (Fin m → ℝ)), D.Nonempty → (∀ x ∈ D, ∀ i, x i = 0 ∨ x i = 1) →
                ∀ (c d : Fin m → ℝ), (∀ x ∈ D, 0 < ∑ i, d i * x i) →
                ∀ (f : ℝ → ℝ), (∀ δ : ℝ, IsLeast ((fun x => ∑ i, (c i - δ * d i) * x i) '' D) (f δ)) →
                ∃ δs : ℝ, f δs = 0 ∧ ∃ xr : ℝ → Fin m → ℝ, (∀ t, xr t ∈ D) ∧ (∀ t, ∑ i, (c i - t * d i) * xr t i = f t) ∧
                  (∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t → -(∑ i, d i * xr t i) ≤ h) := by
            intro m D hDne hD01 c d hdpos f hf
            have hfle : ∀ t, ∀ x ∈ D, f t ≤ ∑ i, (c i - t * d i) * x i := fun t x hx => (hf t).2 ⟨x, hx, rfl⟩
            have hfex : ∀ t, ∃ x ∈ D, ∑ i, (c i - t * d i) * x i = f t := fun t => (hf t).1
            have hL0 : ∀ (x : Fin m → ℝ) (y : ℝ), ∑ i, (c i - y * d i) * x i = ∑ i, c i * x i - y * ∑ i, d i * x i := by
              intro x y
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
            have hDfin : D.Finite := by
              apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin m => ({0,1} : Set ℝ)) (fun _ => Set.toFinite _))
              intro x hx
              simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact hD01 x hx
            have hsd : ∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t ↔ ∀ y, f y ≤ f t + h * (y - t) := by
              intro t h; simp [AccelNewtonDinkelbach.superdiff]
            have hdec : ∀ y z : ℝ, y < z → f z < f y := by
              intro y z hyz
              obtain ⟨x, hx, hxe⟩ := hfex y
              have h1 := hfle z x hx
              rw [hL0] at h1 hxe
              have := hdpos x hx
              nlinarith
            have hminsg : ∀ t, ∀ x ∈ D, ∑ i, (c i - t * d i) * x i = f t →
                -(∑ i, d i * x i) ∈ AccelNewtonDinkelbach.superdiff Set.univ f t := by
              intro t x hx hxe
              rw [hsd]; intro y
              have h1 := hfle y x hx
              rw [hL0] at h1 hxe
              nlinarith
            obtain ⟨xs, hxsD, hxsmin⟩ := Set.exists_min_image D
              (fun x => (∑ i, c i * x i) / (∑ i, d i * x i)) hDfin hDne
            refine ⟨(∑ i, c i * xs i) / (∑ i, d i * xs i), ?_, ?_⟩
            · apply le_antisymm
              · have h1 := hfle ((∑ i, c i * xs i) / (∑ i, d i * xs i)) xs hxsD
                rw [hL0] at h1
                have := hdpos xs hxsD
                rw [div_mul_cancel₀ _ this.ne'] at h1
                linarith
              · obtain ⟨x, hx, hxe⟩ := hfex ((∑ i, c i * xs i) / (∑ i, d i * xs i))
                rw [← hxe, hL0]
                have h1 := hxsmin x hx
                have hW := hdpos x hx
                rw [le_div_iff₀ hW] at h1
                linarith
            have hright : ∀ t, ∃ x ∈ D, ∑ i, (c i - t * d i) * x i = f t ∧
                ∀ h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t → -(∑ i, d i * x i) ≤ h := by
              intro t
              obtain ⟨x, ⟨hxD, hxe⟩, hxmax⟩ := Set.exists_max_image {x | x ∈ D ∧ ∑ i, (c i - t * d i) * x i = f t}
                (fun x => ∑ i, d i * x i) (hDfin.subset (fun x hx => hx.1))
                (by obtain ⟨x, hx, he⟩ := hfex t; exact ⟨x, hx, he⟩)
              refine ⟨x, hxD, hxe, ?_⟩
              intro h hh
              by_contra hlt
              push Not at hlt
              have hev : ∀ x' ∈ D, ∀ᶠ τ in nhdsWithin (0:ℝ) (Set.Ioi 0),
                  f t + h * τ < ∑ i, (c i - (t + τ) * d i) * x' i := by
                intro x' hx'
                by_cases hm : ∑ i, (c i - t * d i) * x' i = f t
                · filter_upwards [self_mem_nhdsWithin] with τ hτ
                  have hτ' : (0:ℝ) < τ := hτ
                  have h1 := hxmax x' ⟨hx', hm⟩
                  rw [hL0]; rw [hL0] at hm
                  have h2 := mul_lt_mul_of_pos_left hlt hτ'
                  have h3 := mul_le_mul_of_nonneg_left h1 hτ'.le
                  nlinarith
                · have hgt : f t < ∑ i, (c i - t * d i) * x' i := lt_of_le_of_ne (hfle t x' hx') (Ne.symm hm)
                  have hε : (0:ℝ) < (∑ i, (c i - t * d i) * x' i - f t) / (|∑ i, d i * x' i + h| + 1) := by
                    apply div_pos (by linarith) (by positivity)
                  filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
                  obtain ⟨hτ0, hτε⟩ := hτ
                  rw [lt_div_iff₀ (by positivity)] at hτε
                  have h2 : τ * (∑ i, d i * x' i + h) ≤ τ * |∑ i, d i * x' i + h| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) hτ0.le
                  rw [hL0]; rw [hL0] at hgt hτε
                  nlinarith
              have hall := (Filter.eventually_all_finite hDfin).mpr hev
              obtain ⟨τ, hτ, hτpos⟩ := (hall.and self_mem_nhdsWithin).exists
              have hτpos' : (0:ℝ) < τ := hτpos
              obtain ⟨x'', hx'', hx''e⟩ := hfex (t + τ)
              have h1 := (hsd _ _).1 hh (t + τ)
              have h2 := hτ x'' hx''
              rw [hx''e] at h2
              have : h * (t + τ - t) = h * τ := by ring
              linarith
            choose xr hxrD hxrE hxrL using hright
            exact ⟨xr, hxrD, hxrE, hxrL⟩

          have partD : ∀ (m : ℕ) (D : Set (Fin m → ℝ))
                (c d : Fin m → ℝ), (∀ x ∈ D, 0 < ∑ i, d i * x i) →
                ∀ (f : ℝ → ℝ),
                (∀ (x : Fin m → ℝ) (y : ℝ), ∑ i, (c i - y * d i) * x i = ∑ i, c i * x i - y * ∑ i, d i * x i) →
                (∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t ↔ ∀ y, f y ≤ f t + h * (y - t)) →
                (∀ y z : ℝ, y < z → f z < f y) →
                (∀ t, ∀ x ∈ D, ∑ i, (c i - t * d i) * x i = f t →
                  -(∑ i, d i * x i) ∈ AccelNewtonDinkelbach.superdiff Set.univ f t) →
                ∀ (δs : ℝ), f δs = 0 → ∀ (xr : ℝ → Fin m → ℝ), (∀ t, xr t ∈ D) →
                (∀ t, ∑ i, (c i - t * d i) * xr t i = f t) →
                (∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t → -(∑ i, d i * xr t i) ≤ h) →
                ∀ (δ g : ℕ → ℝ) (N : ℕ),
                AccelNewtonDinkelbach.IsRun (AccelNewtonDinkelbach.LookAheadStep Set.univ f) Set.univ f δ g N →
                ∃ a : ℕ → ℝ, (∀ k, a k = ∑ i, (c i - δs * d i) * xr (δ k) i) ∧
                  (∀ j, 1 ≤ j → j + 1 < N → 0 < a j) ∧ (∀ j, 1 ≤ j → j + 1 < N → a (j+2) ≤ a j / 2) := by
            intro m D c d hdpos f hL0 hsd hdec hminsg δs hfs xr hxrD hxrE hxrL δ g N hrun
            have hneg : ∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t → h < 0 := by
              intro t h hh
              have h1 := (hsd _ _).1 hh (t - 1)
              have h2 := hdec (t - 1) t (by linarith)
              have : h * (t - 1 - t) = -h := by ring
              linarith
            have hmono : ∀ y z h1 h2, h1 ∈ AccelNewtonDinkelbach.superdiff Set.univ f y →
                h2 ∈ AccelNewtonDinkelbach.superdiff Set.univ f z → y < z → h2 ≤ h1 := by
              intro y z h1 h2 hh1 hh2 hyz
              have a1 := (hsd _ _).1 hh1 z
              have a2 := (hsd _ _).1 hh2 y
              by_contra hc
              push Not at hc
              have : (h1 - h2) * (z - y) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
              nlinarith
            have hroot_lt : ∀ y, f y < 0 → δs < y := by
              intro y hy
              by_contra hc; push Not at hc
              rcases eq_or_lt_of_le hc with h | h
              · rw [h] at hy; linarith
              · have := hdec y δs h; linarith
            have hroot_le : ∀ y, f y ≤ 0 → δs ≤ y := by
              intro y hy
              by_contra hc; push Not at hc
              have := hdec y δs hc; linarith
            obtain ⟨Wr, hWr⟩ : ∃ W : ℕ → ℝ, ∀ k, W k = ∑ i, d i * xr (δ k) i := ⟨_, fun _ => rfl⟩
            refine ⟨fun k => ∑ i, (c i - δs * d i) * xr (δ k) i, fun k => rfl, ?_⟩
            obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = ∑ i, (c i - δs * d i) * xr (δ k) i := ⟨_, fun _ => rfl⟩
            have ha' : ∀ k, a k = f (δ k) + (δ k - δs) * Wr k := by
              intro k; rw [ha, hWr, hL0, ← hxrE (δ k), hL0]; ring
            have hWrpos : ∀ k, 0 < Wr k := fun k => by rw [hWr]; exact hdpos _ (hxrD _)
            have hWrsg : ∀ k, -Wr k ∈ AccelNewtonDinkelbach.superdiff Set.univ f (δ k) := fun k => by
              rw [hWr]; exact hminsg _ _ (hxrD _) (hxrE _)
            have hWrL : ∀ k h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f (δ k) → -Wr k ≤ h := fun k h hh => by
              rw [hWr]; exact hxrL _ _ hh
            suffices H : (∀ j, 1 ≤ j → j + 1 < N → 0 < a j) ∧ (∀ j, 1 ≤ j → j + 1 < N → a (j+2) ≤ a j / 2) by
              simp only [← ha]; exact H
            obtain ⟨hN1, -, hf1, hg1, hg1neg, hstep⟩ := hrun
            have hinv : ∀ k, 1 ≤ k → k ≤ N → g k ∈ AccelNewtonDinkelbach.superdiff Set.univ f (δ k) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => intro _; exact hg1
              | succ k hk ih =>
                intro hkN
                have hs := hstep k hk (by omega)
                simp only [AccelNewtonDinkelbach.LookAheadStep] at hs
                obtain ⟨_, _, _, gd, hgd, _, hcase⟩ := hs
                rcases hcase with ⟨_, _, hg', _, hδ'⟩ | ⟨hδ', hg', _⟩
                · rw [hδ']; exact hg'
                · rw [hδ', hg']; exact hgd
            have hS : ∀ k, 1 ≤ k → k < N →
                f (δ k) < 0 ∧ 0 < -g k ∧ -g (k+1) ≤ -g k ∧ Wr (k+1) ≤ -g k ∧
                (2 * Wr (k+1) ≤ -g k ∨ 2 * (δ (k+1) - δs) ≤ δ k - δs) ∧ 0 ≤ δ (k+1) - δs ∧
                δ (k+1) - δs ≤ δ k - δs ∧ (-g k) * (δ (k+1) - δs) ≤ a k ∧
                a (k+1) ≤ Wr (k+1) * (δ (k+1) - δs) := by
              intro k hk1 hkN
              have hs := hstep k hk1 hkN
              simp only [AccelNewtonDinkelbach.LookAheadStep, AccelNewtonDinkelbach.newtonPoint] at hs
              obtain ⟨_, hfk, _, gd, hgd, _, hcase⟩ := hs
              have hgk_sd := hinv k hk1 hkN.le
              have hgk : g k < 0 := hneg _ _ hgk_sd
              have hgk1_sd := hinv (k+1) (by omega) (by omega)
              have hrpos : 0 < f (δ k) / g k := div_pos_of_neg_of_neg hfk hgk
              have hgne : g k ≠ 0 := hgk.ne
              have hfr : f (δ k) = g k * (f (δ k) / g k) := by field_simp
              generalize f (δ k) / g k = r at hrpos hfr hcase
              -- key facts by cases
              have hkey : δ (k+1) ≤ δ k - r ∧ f (δ (k+1)) ≤ 0 ∧
                  (2 * Wr (k+1) ≤ -g k ∨ 2 * (δ (k+1) - δs) ≤ δ k - δs) := by
                rcases hcase with ⟨_, hfl, _, _, hδ'⟩ | ⟨hδ', _, hfail⟩
                · refine ⟨by rw [hδ']; linarith, by rw [hδ']; exact hfl.le, Or.inl ?_⟩
                  have h1 := (hsd _ _).1 (hWrsg (k+1)) (δ k)
                  rw [hδ'] at h1
                  have e : -Wr (k + 1) * (δ k - (2 * (δ k - r) - δ k)) = -(2 * Wr (k+1) * r) := by ring
                  rw [e] at h1
                  nlinarith
                · have hfd : f (δ (k+1)) ≤ 0 := by
                    have h1 := (hsd _ _).1 hgk_sd (δ k - r)
                    rw [hδ']
                    have e : g k * (δ k - r - δ k) = - (g k * r) := by ring
                    linarith
                  refine ⟨le_of_eq hδ', hfd, Or.inr ?_⟩
                  rcases hfail with h | h | ⟨h, hh, hnot⟩
                  · exact absurd (Set.mem_univ _) h
                  · exact absurd (hminsg _ _ (hxrD _) (hxrE _)) (by rw [h]; exact Set.notMem_empty _)
                  · have hl : ¬ f (2 * (δ k - r) - δ k) < 0 := fun hc => hnot ⟨hc, hneg _ _ hh⟩
                    have : 2 * (δ k - r) - δ k ≤ δs := by
                      by_contra hc; push Not at hc
                      have := hdec δs _ hc; rw [hfs] at this; exact hl this
                    rw [hδ']; linarith
              obtain ⟨hδ', hfk1, hflag⟩ := hkey
              have hlt : δ (k+1) < δ k := by linarith
              have hu1 : 0 ≤ δ (k+1) - δs := by linarith [hroot_le _ hfk1]
              have huk : 0 ≤ δ k - δs := by linarith [hroot_lt _ hfk]
              have hWk := hWrL k (g k) hgk_sd
              refine ⟨hfk, by linarith, ?_, ?_, hflag, hu1, by linarith, ?_, ?_⟩
              · have := hmono _ _ _ _ hgk1_sd hgk_sd hlt; linarith
              · have := hmono _ _ _ _ (hWrsg (k+1)) hgk_sd hlt; linarith
              · rw [ha']
                have h1 : 0 ≤ (Wr k + g k) * (δ k - δs) := mul_nonneg (by linarith) huk
                have h2 : 0 ≤ (-g k) * (δ k - r - δ (k+1)) := mul_nonneg (by linarith) (by linarith)
                nlinarith
              · rw [ha']; nlinarith
            constructor
            · intro j hj1 hjN
              obtain ⟨_, hG, -, -, -, -, -, hGa, -⟩ := hS j hj1 (by omega)
              obtain ⟨hf1', -⟩ := hS (j+1) (by omega) hjN
              have := hroot_lt _ hf1'
              have : 0 < (-g j) * (δ (j+1) - δs) := mul_pos hG (by linarith)
              linarith
            · intro j hj1 hjN
              obtain ⟨_, hG, hG1, -, -, hu1, -, hGa, -⟩ := hS j hj1 (by omega)
              obtain ⟨_, _, _, hW2, hflag, hu2, hu21, _, ha2⟩ := hS (j+1) (by omega) hjN
              have hWp := hWrpos (j+1+1)
              have e : j + 2 = j + 1 + 1 := by omega
              rw [e]
              rcases hflag with h | h
              · have h1 : Wr (j+1+1) * (δ (j+1+1) - δs) ≤ Wr (j+1+1) * (δ (j+1) - δs) :=
                  mul_le_mul_of_nonneg_left hu21 hWp.le
                have h2 : 2 * Wr (j+1+1) * (δ (j+1) - δs) ≤ (-g j) * (δ (j+1) - δs) :=
                  mul_le_mul_of_nonneg_right (by linarith) hu1
                linarith
              · have h1 : Wr (j+1+1) * (2 * (δ (j+1+1) - δs)) ≤ Wr (j+1+1) * (δ (j+1) - δs) :=
                  mul_le_mul_of_nonneg_left h hWp.le
                have h2 : Wr (j+1+1) * (δ (j+1) - δs) ≤ (-g j) * (δ (j+1) - δs) :=
                  mul_le_mul_of_nonneg_right (by linarith) hu1
                linarith

          refine ⟨10, by norm_num, 3, ?_⟩
          intro m hm D hDne hD01 c d hdpos f hf δ g N hrun
          have hfle : ∀ t, ∀ x ∈ D, f t ≤ ∑ i, (c i - t * d i) * x i := fun t x hx => (hf t).2 ⟨x, hx, rfl⟩
          have hfex : ∀ t, ∃ x ∈ D, ∑ i, (c i - t * d i) * x i = f t := fun t => (hf t).1
          have hL0 : ∀ (x : Fin m → ℝ) (y : ℝ), ∑ i, (c i - y * d i) * x i = ∑ i, c i * x i - y * ∑ i, d i * x i := by
            intro x y
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          have hsd : ∀ t h, h ∈ AccelNewtonDinkelbach.superdiff Set.univ f t ↔ ∀ y, f y ≤ f t + h * (y - t) := by
            intro t h; simp [AccelNewtonDinkelbach.superdiff]
          have hdec : ∀ y z : ℝ, y < z → f z < f y := by
            intro y z hyz
            obtain ⟨x, hx, hxe⟩ := hfex y
            have h1 := hfle z x hx
            rw [hL0] at h1 hxe
            have := hdpos x hx
            nlinarith
          have hminsg : ∀ t, ∀ x ∈ D, ∑ i, (c i - t * d i) * x i = f t →
              -(∑ i, d i * x i) ∈ AccelNewtonDinkelbach.superdiff Set.univ f t := by
            intro t x hx hxe
            rw [hsd]; intro y
            have h1 := hfle y x hx
            rw [hL0] at h1 hxe
            nlinarith
          obtain ⟨δs, hfs, xr, hxrD, hxrE, hxrL⟩ := partC m D hDne hD01 c d hdpos f hf
          obtain ⟨a, ha, hpos, hhalf⟩ := partD m D c d hdpos f hL0 hsd hdec hminsg δs hfs xr hxrD hxrE hxrL δ g N hrun
          have hB := partB m ((N - 1) / 2) (fun k => xr (δ (1 + 2 * k))) (fun k i => hD01 _ (hxrD _) i)
            (fun i => c i - δs * d i) (fun k => a (1 + 2 * k)) (fun k => ha (1 + 2 * k))
            (fun k hk => hpos (1 + 2 * k) (by omega) (by omega))
            (fun k hk => by
              have e : 1 + 2 * (k + 1) = (1 + 2 * k) + 2 := by ring
              simp only [e]
              exact hhalf (1 + 2 * k) (by omega) (by omega))
          have hA := partA m ((N - 1) / 2) hm hB
          have hNq : N ≤ 2 * ((N - 1) / 2) + 2 := by omega
          have hNq' : (N:ℝ) ≤ 2 * (((N - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hNq
          linarith

end AccelNewtonDinkelbach.Supplement

theorem solution : type_of% @AccelNewtonDinkelbach.Supplement.theorem_3_6_p2o_stage3 := @AccelNewtonDinkelbach.Supplement.theorem_3_6_p2o_stage3
