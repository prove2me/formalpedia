-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:05:11.128525+00:00
-- url     : https://prove2.me/submissions/060bd1df-7371-407a-9d47-0c766651505c

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL
import Definitions.hex_bd.hex_f7.Def_SinkhornHall_Supplement_Extreme

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 3.5 (the refined blocks are scalable).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 3.5, p.14: "Each submatrix A[I_{κ,α}, J_{κ,α}] is
(r^{κ,α}/R_κ, c^{κ,α}/C_κ)-scalable."

Setting of §2 and §3 (pp.4–5, p.8, p.10): `A` is a nonnegative `n × m` matrix with neither zero
rows nor zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not
assumed. `S` is the family of stable sets of `G(A)`.
For each `κ`, `{X_{κ,α} ⊔ Y_{κ,α}}_α` is a maximal chain from `X_{κ−1} ⊔ Y_{κ−1}` to `X_κ ⊔ Y_κ`
in the family `S_κ` of maximizers of (3.9) at the critical parameter `λ_κ` (pp.13–14);
`I_{κ,α}`, `J_{κ,α}` are (3.10), `r^{κ,α}`, `c^{κ,α}` the restrictions of `r`, `c`.

**Formalization Note.** Stated for every ordered family of extreme stable sets (`ExtremeChain`) and
every choice of the critical parameters and maximal chains (`RefinedChain`), as the paper says
"Choose a maximal set (chain)". Scalability is exact: a scaling with positive vectors and the exact
marginals (`Scalable`). -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (ch : ExtremeChain A r c) (rc : RefinedChain ch) :
    ∀ (k : Fin ch.θ) (a : Fin (rc.α k)),
      Scalable (fun (i : {i // i ∈ rc.I k a}) (j : {j // j ∈ rc.J k a}) => A i j)
        (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k) := by
          classical
          have key : ∀ (I : Finset ι) (J : Finset κ) (p : ι → ℝ) (q : κ → ℝ),
              I.Nonempty → (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) →
              (∑ i ∈ I, p i = ∑ j ∈ J, q j) →
              (∀ j ∈ J, ∃ i ∈ I, 0 < A i j) →
              (∀ X : Finset ι, X ⊆ I → X.Nonempty → X ≠ I →
                ∑ i ∈ X, p i < ∑ j ∈ J.filter (fun j => ∃ i ∈ X, 0 < A i j), q j) →
              Scalable (fun (i : {i // i ∈ I}) (j : {j // j ∈ J}) => A i j)
                (fun i => p i) (fun j => q j) := by
            intro I J p q hIne hp hq hsum hcolJ hgap
            set a : {i // i ∈ I} → {j // j ∈ J} → ℝ := fun i j => A i j with ha_def
            have ha : ∀ i j, 0 ≤ a i j := fun i j => hA _ _
            have hp' : ∀ i : {i // i ∈ I}, 0 < p i := fun i => hp i i.2
            have hq' : ∀ j : {j // j ∈ J}, 0 < q j := fun j => hq j j.2
            have hsum' : ∑ i : {i // i ∈ I}, p i = ∑ j : {j // j ∈ J}, q j := by
              rw [Finset.sum_coe_sort I p, Finset.sum_coe_sort J q]; exact hsum
            have hcol' : ∀ j : {j // j ∈ J}, ∃ i, 0 < a i j := by
              intro j
              obtain ⟨i, hi, h⟩ := hcolJ j j.2
              exact ⟨⟨i, hi⟩, h⟩
            have hgap' : ∀ X : Finset {i // i ∈ I}, X.Nonempty → X ≠ Finset.univ →
                ∑ i ∈ X, p i < ∑ j : {j // j ∈ J}, if (∃ i ∈ X, 0 < a i j) then q j else 0 := by
              intro X hX hXu
              have h1 := hgap (X.map (Function.Embedding.subtype _)) (by
                  intro x hx
                  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
                  obtain ⟨y, _, rfl⟩ := hx
                  exact y.2) (by simpa using hX) (by
                  intro hE
                  apply hXu
                  ext x
                  simp only [Finset.mem_univ, iff_true]
                  have : (x : ι) ∈ X.map (Function.Embedding.subtype _) := by rw [hE]; exact x.2
                  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at this
                  obtain ⟨y, hy, hyx⟩ := this
                  rwa [← Subtype.ext hyx])
              rw [Finset.sum_map, Finset.sum_filter, ← Finset.sum_coe_sort J] at h1
              refine lt_of_lt_of_eq h1 (Finset.sum_congr rfl fun j _ => ?_)
              simp [a, Finset.mem_map]
            obtain ⟨δ, hδ, hδgap⟩ : ∃ δ > 0, ∀ X : Finset {i // i ∈ I}, X.Nonempty → X ≠ Finset.univ →
                ∑ i ∈ X, p i + δ ≤ ∑ j : {j // j ∈ J}, if (∃ i ∈ X, 0 < a i j) then q j else 0 := by
              set T := (Finset.univ : Finset (Finset {i // i ∈ I})).filter
                (fun X => X.Nonempty ∧ X ≠ Finset.univ) with hT_def
              by_cases hT : T.Nonempty
              · obtain ⟨X0, hX0, hmin⟩ := T.exists_min_image (fun X => (∑ j : {j // j ∈ J},
                  if (∃ i ∈ X, 0 < a i j) then q j else 0) - ∑ i ∈ X, p i) hT
                simp only [hT_def, Finset.mem_filter, Finset.mem_univ, true_and] at hX0 hmin
                refine ⟨_, sub_pos.mpr (hgap' X0 hX0.1 hX0.2), ?_⟩
                intro X hX hXu
                have := hmin X ⟨hX, hXu⟩
                linarith
              · refine ⟨1, one_pos, ?_⟩
                intro X hX hXu
                exact absurd ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, hXu⟩⟩ hT
            -- analysis
            set S : ({i // i ∈ I} → ℝ) → {j // j ∈ J} → ℝ :=
              fun u j => ∑ i, a i j * Real.exp (u i) with hS_def
            have hSpos : ∀ u j, 0 < S u j := by
              intro u j
              obtain ⟨i, hi⟩ := hcol' j
              exact lt_of_lt_of_le (mul_pos hi (Real.exp_pos _))
                (Finset.single_le_sum (f := fun i => a i j * Real.exp (u i))
                  (fun i _ => mul_nonneg (ha i j) (Real.exp_pos _).le) (Finset.mem_univ i))
            set G : ({i // i ∈ I} → ℝ) → ℝ :=
              fun u => ∑ j : {j // j ∈ J}, q j * Real.log (S u j) - ∑ i : {i // i ∈ I}, p i * u i with hG_def
            set L : ℝ := -∑ i, ∑ j, |Real.log (a i j)| with hL_def
            have hL : ∀ i j, L ≤ Real.log (a i j) := by
              intro i j
              have h1 : |Real.log (a i j)| ≤ ∑ j, |Real.log (a i j)| :=
                Finset.single_le_sum (f := fun j => |Real.log (a i j)|) (fun _ _ => abs_nonneg _)
                  (Finset.mem_univ j)
              have h2 : ∑ j, |Real.log (a i j)| ≤ ∑ i, ∑ j, |Real.log (a i j)| :=
                Finset.single_le_sum (f := fun i => ∑ j, |Real.log (a i j)|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              have h3 := neg_abs_le (Real.log (a i j))
              linarith
            -- the step function integral
            have hint : ∀ m M w : ℝ, m ≤ w → w ≤ M →
                ∫ τ in m..M, (if τ ≤ w then (1:ℝ) else 0) = w - m := by
              intro m M w hmw hwM
              have hanti : Antitone (fun τ : ℝ => if τ ≤ w then (1:ℝ) else 0) := by
                intro x y hxy
                dsimp only
                split_ifs with h1 h2 h2 <;> first | exact absurd (hxy.trans h1) h2 | norm_num
              rw [← intervalIntegral.integral_add_adjacent_intervals (b := w)
                (hanti.intervalIntegrable) (hanti.intervalIntegrable)]
              have e1 : ∫ τ in m..w, (if τ ≤ w then (1:ℝ) else 0) = ∫ τ in m..w, (1:ℝ) := by
                apply intervalIntegral.integral_congr_ae
                refine Filter.Eventually.of_forall fun τ hτ => ?_
                rw [Set.uIoc_of_le hmw] at hτ
                simp [hτ.2]
              have e2 : ∫ τ in w..M, (if τ ≤ w then (1:ℝ) else 0) = ∫ τ in w..M, (0:ℝ) := by
                apply intervalIntegral.integral_congr_ae
                refine Filter.Eventually.of_forall fun τ hτ => ?_
                rw [Set.uIoc_of_le hwM] at hτ
                simp [not_le.mpr hτ.1]
              rw [e1, e2]
              simp
            have hFanti : ∀ w : ℝ, Antitone (fun τ : ℝ => if τ ≤ w then (1:ℝ) else 0) := by
              intro w x y hxy
              dsimp only
              split_ifs with h1 h2 h2 <;> first | exact absurd (hxy.trans h1) h2 | norm_num
            have hlow : ∀ (u : {i // i ∈ I} → ℝ) (i0 i1 : {i // i ∈ I}), (∀ i, u i0 ≤ u i) →
                (∀ i, u i ≤ u i1) →
                (∑ j : {j // j ∈ J}, q j) * L + δ * (u i1 - u i0) ≤ G u := by
              intro u i0 i1 h0 h1
              have hex : ∀ j, ∃ i, 0 < a i j ∧ ∀ i', 0 < a i' j → u i' ≤ u i := by
                intro j
                obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => 0 < a i j) u
                  (by obtain ⟨i, hi⟩ := hcol' j; exact ⟨i, by simpa using hi⟩)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
                exact ⟨i, hi, hmax⟩
              choose g hg1 hg2 using hex
              have step1 : ∀ j, L + u (g j) ≤ Real.log (S u j) := by
                intro j
                have hle : a (g j) j * Real.exp (u (g j)) ≤ S u j :=
                  Finset.single_le_sum (f := fun i => a i j * Real.exp (u i))
                    (fun i _ => mul_nonneg (ha i j) (Real.exp_pos _).le) (Finset.mem_univ _)
                have := Real.log_le_log (mul_pos (hg1 j) (Real.exp_pos _)) hle
                rw [Real.log_mul (hg1 j).ne' (Real.exp_pos _).ne', Real.log_exp] at this
                linarith [hL (g j) j]
              have step2 : δ * (u i1 - u i0) ≤ ∑ j : {j // j ∈ J}, q j * u (g j) - ∑ i : {i // i ∈ I}, p i * u i := by
                have hmM : u i0 ≤ u i1 := h0 i1
                have hAq : Antitone (fun τ : ℝ => ∑ j : {j // j ∈ J}, q j *
                    (if τ ≤ u (g j) then (1:ℝ) else 0)) := fun x y hxy =>
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hFanti _ hxy) (hq' j).le
                have hAp : Antitone (fun τ : ℝ => ∑ i : {i // i ∈ I}, p i *
                    (if τ ≤ u i then (1:ℝ) else 0)) := fun x y hxy =>
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hFanti _ hxy) (hp' j).le
                have eq1 : ∑ j : {j // j ∈ J}, q j * (u (g j) - u i0) = ∫ τ in (u i0)..(u i1),
                    ∑ j : {j // j ∈ J}, q j * (if τ ≤ u (g j) then (1:ℝ) else 0) := by
                  rw [intervalIntegral.integral_finsetSum (fun j _ =>
                    ((hFanti _).intervalIntegrable).const_mul _)]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [intervalIntegral.integral_const_mul, hint _ _ _ (h0 _) (h1 _)]
                have eq2 : ∑ i : {i // i ∈ I}, p i * (u i - u i0) = ∫ τ in (u i0)..(u i1),
                    ∑ i : {i // i ∈ I}, p i * (if τ ≤ u i then (1:ℝ) else 0) := by
                  rw [intervalIntegral.integral_finsetSum (fun j _ =>
                    ((hFanti _).intervalIntegrable).const_mul _)]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [intervalIntegral.integral_const_mul, hint _ _ _ (h0 _) (h1 _)]
                have eq3 : ∑ j : {j // j ∈ J}, q j * u (g j) - ∑ i : {i // i ∈ I}, p i * u i =
                    ∑ j : {j // j ∈ J}, q j * (u (g j) - u i0) -
                      ∑ i : {i // i ∈ I}, p i * (u i - u i0) := by
                  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum']
                  ring
                rw [eq3, eq1, eq2, ← intervalIntegral.integral_sub hAq.intervalIntegrable
                  hAp.intervalIntegrable]
                have hconst : ∫ τ in (u i0)..(u i1), δ = δ * (u i1 - u i0) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
                rw [← hconst]
                refine intervalIntegral.integral_mono_on_of_le_Ioo hmM intervalIntegrable_const
                  (hAq.intervalIntegrable.sub hAp.intervalIntegrable) (fun τ hτ => ?_)
                set X := Finset.univ.filter (fun i => τ ≤ u i) with hX_def
                have hXne : X.Nonempty := ⟨i1, by simp [X, hτ.2.le]⟩
                have hXu : X ≠ Finset.univ := by
                  intro h
                  have : i0 ∈ X := h ▸ Finset.mem_univ _
                  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at this
                  linarith [hτ.1]
                have hgp := hδgap X hXne hXu
                have eA : ∑ i : {i // i ∈ I}, p i * (if τ ≤ u i then (1:ℝ) else 0) = ∑ i ∈ X, p i := by
                  rw [hX_def, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> simp
                have eB : ∑ j : {j // j ∈ J}, q j * (if τ ≤ u (g j) then (1:ℝ) else 0) =
                    ∑ j : {j // j ∈ J}, if (∃ i ∈ X, 0 < a i j) then q j else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hiff : (τ ≤ u (g j)) ↔ (∃ i ∈ X, 0 < a i j) :=
                    ⟨fun h => ⟨g j, by simp [X, h], hg1 j⟩, fun ⟨i, hi, hai⟩ => by
                      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                      exact hi.trans (hg2 j i hai)⟩
                  by_cases h : τ ≤ u (g j)
                  · rw [if_pos h, if_pos (hiff.mp h), mul_one]
                  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
                rw [eA, eB]
                linarith
              have h3 : ∑ j : {j // j ∈ J}, q j * (L + u (g j)) ≤ ∑ j : {j // j ∈ J}, q j * Real.log (S u j) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (step1 j) (hq' j).le
              have h4 : ∑ j : {j // j ∈ J}, q j * (L + u (g j)) = (∑ j : {j // j ∈ J}, q j) * L + ∑ j : {j // j ∈ J}, q j * u (g j) := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              show _ ≤ ∑ j : {j // j ∈ J}, q j * Real.log (S u j) - ∑ i : {i // i ∈ I}, p i * u i
              linarith
            have : Nonempty {i // i ∈ I} := hIne.to_subtype
            have hshift : ∀ (u : {i // i ∈ I} → ℝ) (t : ℝ), G (fun i => u i - t) = G u := by
              intro u t
              have hSs : ∀ j, S (fun i => u i - t) j = S u j * Real.exp (-t) := by
                intro j
                simp only [hS_def, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [sub_eq_add_neg, Real.exp_add]; ring
              show ∑ j : {j // j ∈ J}, q j * Real.log (S (fun i => u i - t) j) -
                  ∑ i : {i // i ∈ I}, p i * (u i - t) =
                ∑ j : {j // j ∈ J}, q j * Real.log (S u j) - ∑ i : {i // i ∈ I}, p i * u i
              simp only [hSs, Real.log_mul (hSpos u _).ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
                mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum']
              ring
            have hGc : Continuous G := by
              have hc1 : ∀ j, Continuous fun u => S u j := fun j =>
                continuous_finsetSum _ fun i _ =>
                  continuous_const.mul (Real.continuous_exp.comp (continuous_apply i))
              exact (continuous_finsetSum _ fun j _ =>
                continuous_const.mul ((hc1 j).log fun u => (hSpos u j).ne')).sub
                (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
            set B : ℝ := (|G 0| + |(∑ j : {j // j ∈ J}, q j) * L|) / δ with hB_def
            have hB0 : 0 ≤ B := div_nonneg (by positivity) hδ.le
            have hδB : G 0 - (∑ j : {j // j ∈ J}, q j) * L ≤ δ * B := by
              rw [hB_def, mul_div_cancel₀ _ hδ.ne']
              linarith [le_abs_self (G 0), neg_abs_le ((∑ j : {j // j ∈ J}, q j) * L)]
            obtain ⟨u0, hu0K, hmin⟩ := (isCompact_Icc :
                IsCompact (Set.Icc (0 : {i // i ∈ I} → ℝ) (fun _ => B))).exists_isMinOn
              ⟨0, le_refl _, fun _ => hB0⟩ hGc.continuousOn
            rw [isMinOn_iff] at hmin
            have hglob : ∀ v, G u0 ≤ G v := by
              intro v
              obtain ⟨i0, hi0⟩ := Finite.exists_min v
              obtain ⟨i1, hi1⟩ := Finite.exists_max v
              rw [← hshift v (v i0)]
              by_cases hw : v i1 - v i0 ≤ B
              · exact hmin _ ⟨fun i => sub_nonneg.mpr (hi0 i),
                  fun i => (sub_le_sub_right (hi1 i) _).trans hw⟩
              · have hl := hlow (fun i => v i - v i0) i0 i1 (fun i => sub_le_sub_right (hi0 i) _)
                  (fun i => sub_le_sub_right (hi1 i) _)
                have h0 : G u0 ≤ G 0 := hmin _ ⟨le_refl _, fun _ => hB0⟩
                push Not at hw
                have : δ * B < δ * (v i1 - v i0 - (v i0 - v i0)) := by
                  rw [sub_self, sub_zero]; exact mul_lt_mul_of_pos_left hw hδ
                linarith
            have hcrit : ∀ i, ∑ j : {j // j ∈ J}, q j * (a i j * Real.exp (u0 i) / S u0 j) = p i := by
              intro i
              set upd : ℝ → {i // i ∈ I} → ℝ := fun t k => if k = i then u0 k + t else u0 k
                with hupd_def
              have hupd0 : upd 0 = u0 := by funext k; simp [upd]
              have hloc : IsLocalMin (fun t => G (upd t)) 0 := Filter.Eventually.of_forall fun t => by
                show G (upd 0) ≤ G (upd t)
                rw [hupd0]; exact hglob _
              have hSd : ∀ j, HasDerivAt (fun t => S (upd t) j) (a i j * Real.exp (u0 i)) 0 := by
                intro j
                have : ∀ k ∈ (Finset.univ : Finset {i // i ∈ I}),
                    HasDerivAt (fun t => a k j * Real.exp (upd t k))
                      (if k = i then a k j * Real.exp (u0 k) else 0) 0 := by
                  intro k _
                  by_cases hk : k = i
                  · subst hk
                    simp only [upd, if_true]
                    have := ((hasDerivAt_id (0:ℝ)).const_add (u0 k)).exp.const_mul (a k j)
                    simpa using this
                  · simp only [upd, hk, if_false]
                    exact hasDerivAt_const _ _
                have h := HasDerivAt.fun_sum this
                rw [Finset.sum_ite_eq'] at h
                simp only [Finset.mem_univ, if_true] at h
                exact h
              have h2 : HasDerivAt (fun t => ∑ k : {i // i ∈ I}, p k * upd t k) (p i) 0 := by
                have : ∀ k ∈ (Finset.univ : Finset {i // i ∈ I}),
                    HasDerivAt (fun t => p k * upd t k) (if k = i then p k else 0) 0 := by
                  intro k _
                  by_cases hk : k = i
                  · subst hk
                    simp only [upd, if_true]
                    have := ((hasDerivAt_id (0:ℝ)).const_add (u0 k)).const_mul (p k)
                    simpa using this
                  · simp only [upd, hk, if_false]
                    exact hasDerivAt_const _ _
                have h := HasDerivAt.fun_sum this
                rw [Finset.sum_ite_eq'] at h
                simp only [Finset.mem_univ, if_true] at h
                exact h
              have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset {j // j ∈ J}))
                (fun j _ => ((hSd j).log (by rw [hupd0]; exact (hSpos u0 j).ne')).const_mul (q j))
              have hGd := h1.sub h2
              rw [hupd0] at hGd
              exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hGd)
            refine ⟨_, fun i => Real.exp (u0 i), fun j => q j / S u0 j, fun i => Real.exp_pos _,
              fun j => div_pos (hq' j) (hSpos u0 j), fun i j => rfl, ?_, ?_⟩
            · intro i
              show ∑ j : {j // j ∈ J}, a i j * Real.exp (u0 i) * (q j / S u0 j) = p i
              rw [← hcrit i]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            · intro j
              rw [← Finset.sum_mul]
              have := hSpos u0 j
              show S u0 j * (q j / S u0 j) = q j
              field_simp
          intro k a
          have hXsub : rc.Xr k a.succ ⊆ rc.Xr k a.castSucc :=
            (rc.X_anti k a.castSucc_lt_succ).le
          have hYsub : rc.Yr k a.castSucc ⊆ rc.Yr k a.succ :=
            (rc.Y_mono k a.castSucc_lt_succ).le
          have hXss : ch.X k.succ ⊂ ch.X k.castSucc := ch.X_anti k.castSucc_lt_succ
          have hYss : ch.Y k.castSucc ⊂ ch.Y k.succ := ch.Y_mono k.castSucc_lt_succ
          have hXsub' : ch.X k.succ ⊆ ch.X k.castSucc := hXss.subset
          have hYsub' : ch.Y k.castSucc ⊆ ch.Y k.succ := hYss.subset
          have hIdef : rc.I k a = rc.Xr k a.castSucc \ rc.Xr k a.succ := rfl
          have hJdef : rc.J k a = rc.Yr k a.succ \ rc.Yr k a.castSucc := rfl
          have hRdef : ch.Rk k = ∑ i ∈ ch.X k.castSucc \ ch.X k.succ, r i := rfl
          have hCdef : ch.Ck k = ∑ j ∈ ch.Y k.succ \ ch.Y k.castSucc, c j := rfl
          have hR : 0 < ch.Rk k := by
            rw [hRdef]
            exact Finset.sum_pos (fun i _ => hr i) (Finset.sdiff_nonempty.mpr hXss.not_subset)
          have hC : 0 < ch.Ck k := by
            rw [hCdef]
            exact Finset.sum_pos (fun i _ => hc i) (Finset.sdiff_nonempty.mpr hYss.not_subset)
          have hIne : (rc.I k a).Nonempty := by
            rw [hIdef]
            exact Finset.sdiff_nonempty.mpr (rc.X_anti k a.castSucc_lt_succ).not_subset
          have hlamIcc := (rc.lam_crit k).1
          set lam := rc.lam k with hlam_def
          have hma := rc.mem k a.castSucc
          have hmb := rc.mem k a.succ
          have hm0 := rc.mem k 0
          have hmL := rc.mem k (Fin.last _)
          rw [rc.start_X, rc.start_Y] at hm0
          rw [rc.last_X, rc.last_Y] at hmL
          have hVab := le_antisymm (hmb.2 _ _ hma.1) (hma.2 _ _ hmb.1)
          have hV0L := le_antisymm (hmL.2 _ _ hm0.1) (hm0.2 _ _ hmL.1)
          have sX := Finset.sum_sdiff hXsub (f := r)
          have sY := Finset.sum_sdiff hYsub (f := c)
          have sX' := Finset.sum_sdiff hXsub' (f := r)
          have sY' := Finset.sum_sdiff hYsub' (f := c)
          rw [← hIdef] at sX
          rw [← hJdef] at sY
          rw [← hRdef] at sX'
          rw [← hCdef] at sY'
          have e1 : (1 - lam) * ch.Rk k = lam * ch.Ck k := by
            simp only at hV0L; nlinarith
          have e2 : (1 - lam) * ∑ i ∈ rc.I k a, r i = lam * ∑ j ∈ rc.J k a, c j := by
            simp only at hVab; nlinarith
          have hlam0 : 0 < lam := by
            rcases hlamIcc.1.lt_or_eq with h | h
            · exact h
            · exfalso; rw [← h] at e1; nlinarith
          have hlam1 : lam < 1 := by
            rcases hlamIcc.2.lt_or_eq with h | h
            · exact h
            · exfalso; rw [h] at e1; nlinarith
          have hG : ∀ (X' : Finset ι) (Y' : Finset κ), X' ⊆ rc.I k a → Y' ⊆ rc.J k a →
              (∀ i ∈ X', ∀ j ∈ Y', ¬ 0 < A i j) →
              (1 - lam) * ∑ i ∈ X', r i + lam * ∑ j ∈ Y', c j ≤ lam * ∑ j ∈ rc.J k a, c j ∧
              ((1 - lam) * ∑ i ∈ X', r i + lam * ∑ j ∈ Y', c j = lam * ∑ j ∈ rc.J k a, c j →
                (X' = rc.I k a ∧ Y' = ∅) ∨ (X' = ∅ ∧ Y' = rc.J k a)) := by
            intro X' Y' hX' hY' hst
            have hXI : ∀ i ∈ X', i ∈ rc.Xr k a.castSucc ∧ i ∉ rc.Xr k a.succ := by
              intro i hi; have := hX' hi; rwa [hIdef, Finset.mem_sdiff] at this
            have hYJ : ∀ j ∈ Y', j ∈ rc.Yr k a.succ ∧ j ∉ rc.Yr k a.castSucc := by
              intro j hj; have := hY' hj; rwa [hJdef, Finset.mem_sdiff] at this
            have hdX : Disjoint (rc.Xr k a.succ) X' := by
              rw [Finset.disjoint_left]; intro i hi hi'; exact (hXI i hi').2 hi
            have hdY : Disjoint (rc.Yr k a.castSucc) Y' := by
              rw [Finset.disjoint_left]; intro j hj hj'; exact (hYJ j hj').2 hj
            have hstZ : SinkhornHall.IsStable A (rc.Xr k a.succ ∪ X') (rc.Yr k a.castSucc ∪ Y') := by
              intro i hi j hj
              rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
              · exact hma.1 i (hXsub hi) j hj
              · exact hmb.1 i hi j (hYJ j hj).1
              · exact hma.1 i (hXI i hi).1 j hj
              · exact hst i hi j hj
            have hle := hmb.2 _ _ hstZ
            rw [Finset.sum_union hdX, Finset.sum_union hdY] at hle
            refine ⟨by nlinarith, fun heq => ?_⟩
            have hmemZ : (rc.Xr k a.succ ∪ X', rc.Yr k a.castSucc ∪ Y') ∈
                paramMaximizers A r c lam := by
              refine ⟨hstZ, fun X'' Y'' h'' => ?_⟩
              have := hmb.2 X'' Y'' h''
              show _ ≤ (1 - lam) * ∑ i ∈ rc.Xr k a.succ ∪ X', r i +
                lam * ∑ j ∈ rc.Yr k a.castSucc ∪ Y', c j
              rw [Finset.sum_union hdX, Finset.sum_union hdY]
              nlinarith
            have hZsub : rc.Xr k a.succ ∪ X' ⊆ rc.Xr k a.castSucc :=
              Finset.union_subset hXsub (fun i hi => (hXI i hi).1)
            have hWsub : rc.Yr k a.castSucc ∪ Y' ⊆ rc.Yr k a.succ :=
              Finset.union_subset hYsub (fun j hj => (hYJ j hj).1)
            rcases rc.maximal k a _ _ hmemZ hZsub Finset.subset_union_left Finset.subset_union_left
              hWsub with ⟨hZ, hW⟩ | ⟨hZ, hW⟩
            · left; constructor
              · apply Finset.Subset.antisymm hX'
                intro i hi
                rw [hIdef, Finset.mem_sdiff] at hi
                rw [← hZ] at hi
                rcases Finset.mem_union.mp hi.1 with h | h
                · exact absurd h hi.2
                · exact h
              · apply Finset.eq_empty_of_forall_notMem
                intro j hj
                have h1 : j ∈ rc.Yr k a.castSucc := by rw [← hW]; exact Finset.mem_union_right _ hj
                exact (hYJ j hj).2 h1
            · right; constructor
              · apply Finset.eq_empty_of_forall_notMem
                intro i hi
                have h1 : i ∈ rc.Xr k a.succ := by rw [← hZ]; exact Finset.mem_union_right _ hi
                exact (hXI i hi).2 h1
              · apply Finset.Subset.antisymm hY'
                intro j hj
                rw [hJdef, Finset.mem_sdiff] at hj
                rw [← hW] at hj
                rcases Finset.mem_union.mp hj.1 with h | h
                · exact absurd h hj.2
                · exact h
          refine key (rc.I k a) (rc.J k a) (fun i => r i / ch.Rk k) (fun j => c j / ch.Ck k) hIne
            (fun i _ => div_pos (hr i) hR) (fun j _ => div_pos (hc j) hC) ?_ ?_ ?_
          · rw [← Finset.sum_div, ← Finset.sum_div, div_eq_div_iff hR.ne' hC.ne']
            have : lam * ((∑ i ∈ rc.I k a, r i) * ch.Ck k - (∑ j ∈ rc.J k a, c j) * ch.Rk k) = 0 := by
              linear_combination (-(∑ i ∈ rc.I k a, r i)) * e1 + ch.Rk k * e2
            rcases mul_eq_zero.mp this with h | h
            · linarith
            · linarith
          · intro j hj
            by_contra hne
            push Not at hne
            have := (hG (rc.I k a) {j} subset_rfl (Finset.singleton_subset_iff.mpr hj)
              (fun i hi j' hj' => by
                rw [Finset.mem_singleton] at hj'; subst hj'; exact not_lt.mpr (hne i hi))).1
            rw [Finset.sum_singleton] at this
            nlinarith [hc j, e2]
          · intro X hXI hXne hXI'
            have hst : ∀ i ∈ X, ∀ j ∈ (rc.J k a).filter (fun j => ¬ ∃ i ∈ X, 0 < A i j),
                ¬ 0 < A i j := by
              intro i hi j hj h; rw [Finset.mem_filter] at hj; exact hj.2 ⟨i, hi, h⟩
            obtain ⟨hle, heq⟩ := hG X _ hXI (Finset.filter_subset _ _) hst
            have hspl := Finset.sum_filter_add_sum_filter_not (rc.J k a)
              (fun j => ∃ i ∈ X, 0 < A i j) c
            have hlt : (1 - lam) * ∑ i ∈ X, r i + lam * ∑ j ∈ (rc.J k a).filter
                (fun j => ¬ ∃ i ∈ X, 0 < A i j), c j < lam * ∑ j ∈ rc.J k a, c j := by
              refine lt_of_le_of_ne hle fun h => ?_
              rcases heq h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hXI' h1
              · exact hXne.ne_empty h1
            have hlt2 : (1 - lam) * ∑ i ∈ X, r i <
                lam * ∑ j ∈ (rc.J k a).filter (fun j => ∃ i ∈ X, 0 < A i j), c j := by nlinarith
            rw [← Finset.sum_div, ← Finset.sum_div, div_lt_div_iff₀ hR hC]
            have e1' : (1 - lam) * ch.Rk k * ∑ i ∈ X, r i = lam * ch.Ck k * ∑ i ∈ X, r i := by rw [e1]
            have h3 : lam * ((∑ i ∈ X, r i) * ch.Ck k) <
                lam * ((∑ j ∈ (rc.J k a).filter (fun j => ∃ i ∈ X, 0 < A i j), c j) * ch.Rk k) := by
              nlinarith [mul_lt_mul_of_pos_right hlt2 hR]
            exact lt_of_mul_lt_mul_left h3 hlam0.le
