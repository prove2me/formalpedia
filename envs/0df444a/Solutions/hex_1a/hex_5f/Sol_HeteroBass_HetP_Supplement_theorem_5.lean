-- Prove2me | solution 1 for HeteroBass.HetP.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:37.950262+00:00
-- url     : https://prove2.me/submissions/b8f78a7b-91e7-40de-af76-f2d859881e29

import Mathlib
import Definitions.hex_a7.hex_7b.Def_HeteroBass_HetP_Model

open HeteroBass
open HeteroBass.HetP

theorem solution {M : ℕ} (hM : 2 ≤ M) (p q : Fin M → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hphet : ∃ i j, p i ≠ p j) (hqhet : ∃ i j, q i ≠ q j)
    (hpord : Monotone p) (hqord : Monotone q) (t : ℝ) (ht : 0 < t) :
    expectedFraction p (completeQ q) t <
      expectedFraction (fun _ : Fin M => mean p)
        (completeQ (fun _ : Fin M => mean q)) t := by
          classical
          have hM1 : (0:ℝ) < (M:ℝ) - 1 := by
            have : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
            linarith
          have hM0 : (0:ℝ) < (M:ℝ) := by linarith
          -- scalar linear ODE comparison
          have hode : ∀ (c : ℝ) (y g : ℝ → ℝ), (∀ s, HasDerivAt y (-c * y s + g s) s) → 0 ≤ y 0 →
              (∀ s, 0 ≤ s → 0 ≤ g s) → ∀ s, 0 ≤ s →
              (0 ≤ y s ∧ (0 < y 0 → 0 < y s) ∧ ((∀ u, 0 < u → 0 < g u) → 0 < s → 0 < y s)) := by
            intro c y g hy hy0 hg s hs
            have hz : ∀ s, HasDerivAt (fun s => Real.exp (c * s) * y s) (Real.exp (c * s) * g s) s := by
              intro s
              have h1 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
                have := ((hasDerivAt_id s).const_mul c).exp
                simpa using this
              exact (h1.fun_mul (hy s)).congr_deriv (by ring)
            have hcont : ContinuousOn (fun s => Real.exp (c * s) * y s) (Set.Ici 0) :=
              fun s _ => (hz s).continuousAt.continuousWithinAt
            have hmono : MonotoneOn (fun s => Real.exp (c * s) * y s) (Set.Ici 0) := by
              apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
              · exact fun s _ => (hz s).differentiableAt.differentiableWithinAt
              · intro s hs
                rw [interior_Ici] at hs
                rw [(hz s).deriv]
                exact mul_nonneg (Real.exp_pos _).le (hg s (le_of_lt hs))
            have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
            simp only [mul_zero, Real.exp_zero, one_mul] at h0
            have hE := Real.exp_pos (c * s)
            refine ⟨?_, ?_, ?_⟩
            · exact nonneg_of_mul_nonneg_right (le_trans hy0 h0) hE
            · intro hy0'
              exact (mul_pos_iff_of_pos_left hE).mp (lt_of_lt_of_le hy0' h0)
            · intro hg' hs'
              have hsm : StrictMonoOn (fun s => Real.exp (c * s) * y s) (Set.Ici 0) := by
                apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
                intro s hs
                rw [interior_Ici] at hs
                rw [(hz s).deriv]
                exact mul_pos (Real.exp_pos _) (hg' s hs)
              have h1 := hsm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs'
              simp only [mul_zero, Real.exp_zero, one_mul] at h1
              exact (mul_pos_iff_of_pos_left hE).mp (lt_of_le_of_lt hy0 h1)
          -- rates
          have hX : ∀ (p q : Fin M → ℝ) (S : Finset (Fin M)) (j : Fin M), j ∉ S →
              adoptRate p (completeQ q) S j = p j + (S.card : ℝ) * (q j / ((M:ℝ) - 1)) := by
            intro p q S j hj
            unfold adoptRate completeQ
            congr 1
            rw [Finset.sum_congr rfl (g := fun _ => q j / ((M:ℝ) - 1))]
            · simp
            · intro k hk
              rw [if_neg]
              rintro rfl
              exact hj hk
          have hSS : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (S : Finset (Fin M)),
              adopterJumpRate p Q S S = 0 := by
            intro p Q S
            unfold adopterJumpRate
            apply Finset.sum_eq_zero
            intro j hj
            rw [if_neg]
            intro h
            have : j ∈ S := by rw [h]; exact Finset.mem_insert_self j S
            exact (Finset.mem_compl.mp hj) this
          have hjump : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (S : Finset (Fin M))
              (f : Finset (Fin M) → ℝ), ∑ T, adopterJumpRate p Q S T * f T
              = ∑ j ∈ Sᶜ, adoptRate p Q S j * f (insert j S) := by
            intro p Q S f
            unfold adopterJumpRate
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            simp [ite_mul]
          have hgen : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (S T : Finset (Fin M)),
              generator p Q S T = adopterJumpRate p Q S T
              - (if T = S then ∑ j ∈ Sᶜ, adoptRate p Q S j else 0) := by
            intro p Q S T
            have h1 := hjump p Q S (fun _ => 1)
            simp only [mul_one] at h1
            rw [← h1]
            unfold generator finiteJumpGenerator
            by_cases h : S = T
            · subst h
              have : ∀ U, (if U = S then 0 else adopterJumpRate p Q S U) = adopterJumpRate p Q S U := by
                intro U
                split_ifs with hU
                · rw [hU, hSS]
                · rfl
              simp [this, hSS]
            · have h' : ¬ T = S := fun e => h e.symm
              simp [h, h']
          -- backward action
          have hG : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (g : Finset (Fin M) → ℝ)
              (S : Finset (Fin M)), ∑ T, generator p Q S T * g T
                = ∑ j ∈ Sᶜ, adoptRate p Q S j * (g (insert j S) - g S) := by
            intro p Q g S
            simp only [hgen, sub_mul, Finset.sum_sub_distrib, hjump, mul_sub, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
          -- forward action
          have hGf : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (w : Finset (Fin M) → ℝ)
              (S : Finset (Fin M)), ∑ R, w R * generator p Q R S
                = -(∑ j ∈ Sᶜ, adoptRate p Q S j) * w S
                  + ∑ k ∈ S, adoptRate p Q (S.erase k) k * w (S.erase k) := by
            intro p Q w S
            simp only [hgen, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, if_true]
            have : ∑ R, w R * adopterJumpRate p Q R S
                = ∑ k ∈ S, adoptRate p Q (S.erase k) k * w (S.erase k) := by
              unfold adopterJumpRate
              have e1 : ∀ R : Finset (Fin M), w R * (∑ j ∈ Rᶜ, if S = insert j R then adoptRate p Q R j else 0)
                  = ∑ j, if j ∉ R ∧ S = insert j R then w R * adoptRate p Q R j else 0 := by
                intro R
                rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ R)]
                have z : ∑ j ∈ Finset.univ.filter (fun j => j ∈ R),
                    (if j ∉ R ∧ S = insert j R then w R * adoptRate p Q R j else 0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro j hj
                  rw [if_neg]
                  intro h
                  exact h.1 (Finset.mem_filter.mp hj).2
                rw [z, zero_add]
                apply Finset.sum_congr
                · ext j; simp
                · intro j hj
                  have : j ∉ R := by simpa using hj
                  by_cases h : S = insert j R <;> simp [h, this]
              simp only [e1]
              rw [Finset.sum_comm]
              rw [← Finset.sum_subset (Finset.subset_univ S)]
              · apply Finset.sum_congr rfl
                intro k hk
                rw [Finset.sum_eq_single (S.erase k)]
                · rw [if_pos]
                  · ring
                  · exact ⟨Finset.notMem_erase k S, (Finset.insert_erase hk).symm⟩
                · intro R _ hR
                  rw [if_neg]
                  rintro ⟨h1, h2⟩
                  apply hR
                  rw [h2, Finset.erase_insert h1]
                · simp
              · intro k _ hk
                apply Finset.sum_eq_zero
                intro R _
                rw [if_neg]
                rintro ⟨h1, h2⟩
                apply hk
                rw [h2]
                exact Finset.mem_insert_self _ _
            rw [this]
            ring
          -- forward equation
          have hfwd : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (S : Finset (Fin M)) (s : ℝ),
              HasDerivAt (fun s => transition p Q s ∅ S)
                (∑ R, transition p Q s ∅ R * generator p Q R S) s := by
            intro p Q S s
            letI : NormedRing (Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ) := Matrix.linftyOpNormedRing
            letI : NormedAlgebra ℝ (Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ) :=
              Matrix.linftyOpNormedAlgebra
            let L : Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ →ₗ[ℝ] ℝ :=
              { toFun := fun X => X ∅ S
                map_add' := fun X Y => rfl
                map_smul' := fun c X => rfl }
            have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (generator p Q) s
            have h2 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s h1
            exact h2
          have hw0 : ∀ (p : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (S : Finset (Fin M)),
              transition p Q 0 ∅ S = if S = ∅ then 1 else 0 := by
            intro p Q S
            have h0 : transition p Q 0 = 1 := by
              unfold transition
              rw [zero_smul]
              exact NormedSpace.exp_zero
            rw [h0, Matrix.one_apply]
            by_cases h : S = ∅
            · simp [h]
            · simp [h, Ne.symm h]
          -- the homogeneous death chain
          obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ n, r n = ((M:ℝ) - n) * (mean p + n * (mean q / ((M:ℝ) - 1))) :=
            ⟨_, fun _ => rfl⟩
          have hmp : 0 ≤ mean p := div_nonneg (Finset.sum_nonneg fun i _ => hp i) hM0.le
          have hmq : 0 ≤ mean q := div_nonneg (Finset.sum_nonneg fun i _ => (hq i).le) hM0.le
          have hr0 : ∀ n, n ≤ M → 0 ≤ r n := by
            intro n hn
            rw [hr]
            have : (n:ℝ) ≤ M := by exact_mod_cast hn
            have h2 : 0 ≤ mean q / ((M:ℝ) - 1) := div_nonneg hmq hM1.le
            exact mul_nonneg (by linarith) (by positivity)
          have hrM : r M = 0 := by rw [hr]; simp
          obtain ⟨v, hvd, hv0, hvM⟩ : ∃ v : ℝ → ℕ → ℝ,
              (∀ n, n ≤ M → ∀ s, HasDerivAt (fun s => v s n) (r n * (v s (n+1) - v s n)) s) ∧
              (∀ n, n ≤ M → v 0 n = n) ∧ (∀ s, v s (M+1) = v s M) := by
            letI : NormedRing (Matrix (Fin (M+1)) (Fin (M+1)) ℝ) := Matrix.linftyOpNormedRing
            letI : NormedAlgebra ℝ (Matrix (Fin (M+1)) (Fin (M+1)) ℝ) := Matrix.linftyOpNormedAlgebra
            let A : Matrix (Fin (M+1)) (Fin (M+1)) ℝ := fun n m =>
              (if m.val = n.val + 1 then r n else 0) - (if m = n then r n else 0)
            let u : ℝ → Fin (M+1) → ℝ := fun s n => ∑ m, (NormedSpace.exp (s • A)) n m * (m.val : ℝ)
            have hu : ∀ n s, HasDerivAt (fun s => u s n) (∑ k, A n k * u s k) s := by
              intro n s
              let L : Matrix (Fin (M+1)) (Fin (M+1)) ℝ →ₗ[ℝ] ℝ :=
                { toFun := fun X => ∑ m, X n m * (m.val : ℝ)
                  map_add' := by
                    intro X Y
                    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
                  map_smul' := by
                    intro c X
                    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
              have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
              have h2 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s h1
              have e2 : (∑ k, A n k * u s k) = L (A * NormedSpace.exp (s • A)) := by
                simp only [L, u, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_mul,
                  Finset.mul_sum]
                rw [Finset.sum_comm]
                simp only [mul_assoc]
              rw [e2]
              exact h2
            have hlt : ∀ n, min n M < M + 1 := fun n => Nat.lt_succ_of_le (min_le_right _ _)
            refine ⟨fun s n => u s ⟨min n M, hlt n⟩, ?_, ?_, ?_⟩
            · intro n hn s
              convert hu ⟨min n M, hlt n⟩ s using 1
              have hmin : min n M = n := min_eq_left hn
              simp only [A, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, if_true, hmin, mul_sub]
              congr 1
              rcases Nat.lt_or_ge n M with h | h
              · rw [Finset.sum_eq_single (⟨n+1, by omega⟩ : Fin (M+1))]
                · have : min (n+1) M = n+1 := min_eq_left h
                  simp [this]
                · intro b _ hb
                  rw [if_neg]
                  intro h'
                  exact hb (Fin.ext h')
                · simp
              · have : n = M := le_antisymm hn h
                subst this
                rw [hrM, zero_mul]
                symm
                apply Finset.sum_eq_zero
                intro b _
                simp
            · intro n hn
              have hmin : min n M = n := min_eq_left hn
              simp only [u, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq, Finset.mem_univ, if_true, hmin]
            · intro s
              simp
          have hDpos : ∀ k n, n + k + 1 = M → ∀ s, 0 ≤ s → 0 < v s (n+1) - v s n := by
            intro k
            induction k with
            | zero =>
              intro n hn s hs
              have hder : ∀ s, HasDerivAt (fun s => v s (n+1) - v s n)
                  (-(r n) * (v s (n+1) - v s n) + 0) s := by
                intro s
                have e0 : r (n+1) = 0 := by rw [show n + 1 = M by omega, hrM]
                refine ((hvd (n+1) (by omega) s).fun_sub (hvd n (by omega) s)).congr_deriv ?_
                rw [e0]
                ring
              have h := hode (r n) _ (fun _ => 0) hder (by
                rw [hv0 _ (by omega), hv0 _ (by omega)]; push_cast; linarith) (fun _ _ => le_rfl) s hs
              apply h.2.1
              rw [hv0 _ (by omega), hv0 _ (by omega)]; push_cast; linarith
            | succ k ih =>
              intro n hn s hs
              have hder : ∀ s, HasDerivAt (fun s => v s (n+1) - v s n)
                  (-(r n) * (v s (n+1) - v s n) + r (n+1) * (v s (n+1+1) - v s (n+1))) s := by
                intro s
                exact ((hvd (n+1) (by omega) s).fun_sub (hvd n (by omega) s)).congr_deriv (by ring)
              have h := hode (r n) _ _ hder (by
                rw [hv0 _ (by omega), hv0 _ (by omega)]; push_cast; linarith)
                (fun s hs => mul_nonneg (hr0 _ (by omega)) (ih (n+1) (by omega) s hs).le) s hs
              apply h.2.1
              rw [hv0 _ (by omega), hv0 _ (by omega)]; push_cast; linarith
          have hDnn : ∀ n, n ≤ M → ∀ s, 0 ≤ s → 0 ≤ v s (n+1) - v s n := by
            intro n hn s hs
            rcases Nat.lt_or_ge n M with h | h
            · exact (hDpos (M - 1 - n) n (by omega) s hs).le
            · have : n = M := le_antisymm hn h
              subst this
              rw [hvM, sub_self]
          -- Duhamel derivative
          have hF : ∀ (p q : Fin M → ℝ) (s : ℝ),
              HasDerivAt (fun s => ∑ S, transition p (completeQ q) s ∅ S * v (t - s) S.card)
                (∑ S, transition p (completeQ q) s ∅ S *
                  ((∑ j ∈ Sᶜ, (p j + (S.card : ℝ) * (q j / ((M:ℝ) - 1)))) - r S.card) *
                    (v (t - s) (S.card + 1) - v (t - s) S.card)) s := by
            intro p q s
            have hcard : ∀ S : Finset (Fin M), S.card ≤ M := by
              intro S
              simpa using Finset.card_le_univ S
            have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin M))), HasDerivAt
                (fun s => transition p (completeQ q) s ∅ S * v (t - s) S.card)
                ((∑ R, transition p (completeQ q) s ∅ R * generator p (completeQ q) R S) * v (t - s) S.card
                  + transition p (completeQ q) s ∅ S *
                    (-(r S.card * (v (t - s) (S.card + 1) - v (t - s) S.card)))) s := by
              intro S _
              have h2 : HasDerivAt (fun s => v (t - s) S.card)
                  (-(r S.card * (v (t - s) (S.card + 1) - v (t - s) S.card))) s := by
                have := (hvd S.card (hcard S) (t - s)).comp_const_sub t s
                exact this
              exact (hfwd p (completeQ q) S s).fun_mul h2
            have h3 := HasDerivAt.fun_sum h1
            refine h3.congr_deriv ?_
            rw [Finset.sum_add_distrib]
            have e1 : ∑ S, (∑ R, transition p (completeQ q) s ∅ R * generator p (completeQ q) R S)
                  * v (t - s) S.card
                = ∑ R, transition p (completeQ q) s ∅ R *
                  ((∑ j ∈ Rᶜ, (p j + (R.card : ℝ) * (q j / ((M:ℝ) - 1)))) *
                    (v (t - s) (R.card + 1) - v (t - s) R.card)) := by
              simp only [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro R _
              have := hG p (completeQ q) (fun S => v (t - s) S.card) R
              simp only [mul_assoc]
              rw [← Finset.mul_sum, this]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              have hj' := Finset.mem_compl.mp hj
              rw [hX p q R j hj', Finset.card_insert_of_notMem hj']
            rw [e1, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro S _
            ring
          have hF0 : ∀ (p q : Fin M → ℝ),
              ∑ S, transition p (completeQ q) 0 ∅ S * v (t - 0) S.card = v t 0 := by
            intro p q
            simp [hw0]
          have hFt : ∀ (p q : Fin M → ℝ),
              ∑ S, transition p (completeQ q) t ∅ S * v (t - t) S.card
                = ∑ S : Finset (Fin M), (S.card : ℝ) * transition p (completeQ q) t ∅ S := by
            intro p q
            apply Finset.sum_congr rfl
            intro S _
            rw [sub_self, hv0 _ (by simpa using Finset.card_le_univ S), mul_comm]
          -- homogeneous value
          have hhom : ∑ S : Finset (Fin M), (S.card : ℝ) *
              transition (fun _ => mean p) (completeQ (fun _ => mean q)) t ∅ S = v t 0 := by
            rw [← hFt, ← hF0 (fun _ => mean p) (fun _ => mean q)]
            have hc : ∀ s, HasDerivAt (fun s => ∑ S : Finset (Fin M), transition (fun _ : Fin M => mean p)
                (completeQ (fun _ : Fin M => mean q)) s ∅ S * v (t - s) S.card) 0 s := by
              intro s
              convert hF (fun _ => mean p) (fun _ => mean q) s using 1
              symm
              apply Finset.sum_eq_zero
              intro S _
              have : (∑ j ∈ Sᶜ, (mean p + (S.card : ℝ) * (mean q / ((M:ℝ) - 1)))) - r S.card = 0 := by
                rw [hr, Finset.sum_const, Finset.card_compl, nsmul_eq_mul, Fintype.card_fin,
                  Nat.cast_sub (by simpa using Finset.card_le_univ S)]
                ring
              rw [this]
              ring
            exact is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) t 0
          -- heterogeneous process
          obtain ⟨X, hXd⟩ : ∃ X : ℕ → Fin M → ℝ, ∀ n j, X n j = p j + (n:ℝ) * (q j / ((M:ℝ) - 1)) :=
            ⟨_, fun _ _ => rfl⟩
          have hX0 : ∀ n j, 0 ≤ X n j := by
            intro n j
            rw [hXd]
            have := div_nonneg (hq j).le hM1.le
            have := hp j
            positivity
          have hXm : ∀ n i j, i ≤ j → X n i ≤ X n j := by
            intro n i j hij
            rw [hXd, hXd]
            have h1 := hpord hij
            have h2 : q i / ((M:ℝ) - 1) ≤ q j / ((M:ℝ) - 1) := by
              gcongr
              exact hqord hij
            have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
            linarith
          obtain ⟨w, hw⟩ : ∃ w : ℝ → Finset (Fin M) → ℝ, ∀ s S, w s S = transition p (completeQ q) s ∅ S :=
            ⟨_, fun _ _ => rfl⟩
          have hwd : ∀ S s, HasDerivAt (fun s => w s S) (-(∑ j ∈ Sᶜ, X S.card j) * w s S
              + ∑ k ∈ S, X (S.card - 1) k * w s (S.erase k)) s := by
            intro S s
            have h := hfwd p (completeQ q) S s
            simp only [hw]
            convert h using 1
            rw [hGf]
            congr 1
            · congr 2
              apply Finset.sum_congr rfl
              intro j hj
              rw [hX p q S j (Finset.mem_compl.mp hj), hXd]
            · apply Finset.sum_congr rfl
              intro k hk
              rw [hX p q (S.erase k) k (Finset.notMem_erase k S), hXd, Finset.card_erase_of_mem hk]
          have hw0' : ∀ S, w 0 S = if S = ∅ then 1 else 0 := by
            intro S
            rw [hw, hw0]
          have hwnn : ∀ n S, S.card = n → ∀ s, 0 ≤ s → 0 ≤ w s S := by
            intro n
            induction n with
            | zero =>
              intro S hS s hs
              refine (hode _ _ _ (hwd S) ?_ ?_ s hs).1
              · simp only [hw0']; split_ifs <;> norm_num
              · intro s hs
                have : S = ∅ := Finset.card_eq_zero.mp hS
                simp [this]
            | succ n ih =>
              intro S hS s hs
              refine (hode _ _ _ (hwd S) ?_ ?_ s hs).1
              · simp only [hw0']; split_ifs <;> norm_num
              · intro s hs
                apply Finset.sum_nonneg
                intro k hk
                refine mul_nonneg (hX0 _ _) (ih _ ?_ s hs)
                rw [Finset.card_erase_of_mem hk, hS]; rfl
          have hwe : ∀ s, 0 ≤ s → 0 < w s ∅ := by
            intro s hs
            refine (hode _ _ _ (hwd ∅) ?_ ?_ s hs).2.1 ?_
            · simp [hw0']
            · intro s hs; simp
            · simp [hw0']
          -- derivative of a difference
          have hdiff : ∀ U : Finset (Fin M), ∀ i j, i ∉ U → j ∉ U → i ≠ j → ∀ s,
              HasDerivAt (fun s => w s (insert j U) - w s (insert i U))
                (-(∑ l ∈ (insert j U)ᶜ, X (U.card + 1) l) * (w s (insert j U) - w s (insert i U))
                  + ((X (U.card + 1) j - X (U.card + 1) i) * w s (insert i U)
                    + (X U.card j - X U.card i) * w s U
                    + ∑ k ∈ U, X U.card k * (w s (insert j (U.erase k)) - w s (insert i (U.erase k))))) s := by
            intro U i j hi hj hij s
            have hone : ∀ a, a ∉ U → ∑ k ∈ insert a U, X ((insert a U).card - 1) k * w s ((insert a U).erase k)
                = X U.card a * w s U + ∑ k ∈ U, X U.card k * w s (insert a (U.erase k)) := by
              intro a ha
              rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.erase_insert ha]
              simp only [Nat.add_sub_cancel]
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.erase_insert_of_ne]
              rintro rfl
              exact ha hk
            have hcomp : ∑ l ∈ (insert i U)ᶜ, X (U.card + 1) l
                = ∑ l ∈ (insert j U)ᶜ, X (U.card + 1) l + X (U.card + 1) j - X (U.card + 1) i := by
              have h1 := Finset.sum_add_sum_compl (insert i U) (X (U.card+1))
              have h2 := Finset.sum_add_sum_compl (insert j U) (X (U.card+1))
              rw [Finset.sum_insert hi] at h1
              rw [Finset.sum_insert hj] at h2
              linarith
            have h := (hwd (insert j U) s).fun_sub (hwd (insert i U) s)
            rw [hone i hi, hone j hj, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
              hcomp] at h
            refine h.congr_deriv ?_
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          have hwm : ∀ n, ∀ U : Finset (Fin M), U.card = n → ∀ i j, i ∉ U → j ∉ U → i < j → ∀ s, 0 ≤ s →
              w s (insert i U) ≤ w s (insert j U) := by
            intro n
            induction n with
            | zero =>
              intro U hU i j hi hj hij s hs
              have hUe : U = ∅ := Finset.card_eq_zero.mp hU
              have h := (hode _ _ _ (hdiff U i j hi hj hij.ne) (by simp [hw0']) ?_ s hs).1
              · linarith
              · intro s hs
                subst hUe
                simp only [Finset.sum_empty, add_zero]
                have h1 := hXm (Finset.card (∅ : Finset (Fin M)) + 1) i j hij.le
                have h2 := hXm (Finset.card (∅ : Finset (Fin M))) i j hij.le
                have h3 := hwnn _ (insert i ∅) rfl s hs
                have h4 := hwnn _ ∅ rfl s hs
                exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) h4)
            | succ n ih =>
              intro U hU i j hi hj hij s hs
              have h := (hode _ _ _ (hdiff U i j hi hj hij.ne) (by simp [hw0']) ?_ s hs).1
              · linarith
              · intro s hs
                have h1 := hXm (U.card + 1) i j hij.le
                have h2 := hXm (U.card) i j hij.le
                have h3 := hwnn _ (insert i U) rfl s hs
                have h4 := hwnn _ U rfl s hs
                refine add_nonneg (add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) h4)) ?_
                apply Finset.sum_nonneg
                intro k hk
                refine mul_nonneg (hX0 _ _) ?_
                have := ih (U.erase k) (by rw [Finset.card_erase_of_mem hk, hU]; rfl) i j
                  (fun h => hi (Finset.mem_of_mem_erase h)) (fun h => hj (Finset.mem_of_mem_erase h)) hij s hs
                linarith
          have hws : ∀ i j, i < j → p i < p j → ∀ s, 0 < s → w s {i} < w s {j} := by
            intro i j hij hpij s hs
            have h := (hode _ _ _ (hdiff ∅ i j (by simp) (by simp) hij.ne) (by simp [hw0']) ?_ s hs.le).2.2 ?_ hs
            · simp only [insert_empty_eq] at h; linarith
            · intro s hs
              simp only [Finset.sum_empty, add_zero]
              have h1 := hXm (Finset.card (∅ : Finset (Fin M)) + 1) i j hij.le
              have h2 := hXm (Finset.card (∅ : Finset (Fin M))) i j hij.le
              have h3 := hwnn _ (insert i ∅) rfl s hs
              have h4 := hwnn _ ∅ rfl s hs
              exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) h4)
            · intro s hs
              simp only [Finset.sum_empty, add_zero]
              have h1 := hXm (Finset.card (∅ : Finset (Fin M)) + 1) i j hij.le
              have h3 := hwnn _ (insert i ∅) rfl s hs.le
              have h4 := hwe s hs.le
              refine add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h3) (mul_pos ?_ h4)
              rw [hXd, hXd]
              simp
              exact hpij
          -- inclusion probabilities
          obtain ⟨P, hP⟩ : ∃ P : ℝ → ℕ → Fin M → ℝ, ∀ s n j, P s n j =
              ∑ S : Finset (Fin M), if j ∈ S ∧ S.card = n then w s S else 0 := ⟨_, fun _ _ _ => rfl⟩
          have hPdiff : ∀ s n i j, i < j → P s n j - P s n i = ∑ S : Finset (Fin M),
              if j ∈ S ∧ i ∉ S ∧ S.card = n then w s S - w s (insert i (S.erase j)) else 0 := by
            intro s n i j hij
            have hi : P s n i = ∑ S : Finset (Fin M),
                if j ∈ S ∧ S.card = n then w s (S.map (Equiv.swap i j).toEmbedding) else 0 := by
              rw [hP]
              refine Finset.sum_bij' (fun S _ => S.map (Equiv.swap i j).toEmbedding)
                (fun S _ => S.map (Equiv.swap i j).toEmbedding) ?_ ?_ ?_ ?_ ?_
              · intro S _; simp
              · intro S _; simp
              · intro S _; ext x; simp
              · intro S _; ext x; simp
              · intro S _
                have e : (S.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = S := by
                  ext x; simp
                rw [e]
                simp
            rw [hi, hP, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro S _
            by_cases h1 : j ∈ S ∧ S.card = n
            · by_cases h2 : i ∈ S
              · have : S.map (Equiv.swap i j).toEmbedding = S := by
                  ext x
                  simp only [Finset.mem_map_equiv, Equiv.symm_swap]
                  by_cases hxi : x = i
                  · subst hxi; simp [h1.1, h2]
                  by_cases hxj : x = j
                  · subst hxj; simp [h1.1, h2]
                  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
                rw [this, if_pos h1, if_neg (fun h => h.2.1 h2), sub_self]
              · have : S.map (Equiv.swap i j).toEmbedding = insert i (S.erase j) := by
                  ext x
                  simp only [Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_insert, Finset.mem_erase]
                  by_cases hxi : x = i
                  · subst hxi; simp [h1.1]
                  by_cases hxj : x = j
                  · subst hxj; simp [h2, hxi]
                  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
                  simp [hxi, hxj]
                rw [this, if_pos h1, if_pos h1, if_pos ⟨h1.1, h2, h1.2⟩]
            · rw [if_neg h1, if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.2⟩), sub_self]
          have hterm : ∀ s, 0 ≤ s → ∀ n i j, i < j → ∀ S : Finset (Fin M),
              0 ≤ if j ∈ S ∧ i ∉ S ∧ S.card = n then w s S - w s (insert i (S.erase j)) else 0 := by
            intro s hs n i j hij S
            split_ifs with h
            · have := hwm _ (S.erase j) rfl i j (fun h' => h.2.1 (Finset.mem_of_mem_erase h'))
                (Finset.notMem_erase j S) hij s hs
              rw [Finset.insert_erase h.1] at this
              linarith
            · exact le_rfl
          have hPm : ∀ s, 0 ≤ s → ∀ n i j, i < j → P s n i ≤ P s n j := by
            intro s hs n i j hij
            have := hPdiff s n i j hij
            have h2 := Finset.sum_nonneg (fun S (_ : S ∈ Finset.univ) => hterm s hs n i j hij S)
            linarith
          have hPs : ∀ s, 0 < s → ∀ i j, i < j → p i < p j → P s 1 i < P s 1 j := by
            intro s hs i j hij hpij
            have h1 := hPdiff s 1 i j hij
            have h2 := Finset.single_le_sum (fun S (_ : S ∈ Finset.univ) => hterm s hs.le 1 i j hij S)
              (Finset.mem_univ {j})
            rw [← h1] at h2
            have h3 : i ∉ ({j} : Finset (Fin M)) := by simpa using hij.ne
            rw [if_pos ⟨Finset.mem_singleton_self j, h3, Finset.card_singleton j⟩] at h2
            have h4 := hws i j hij hpij s hs
            simp at h2
            linarith
          -- block identity
          have hblock : ∀ s n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => S.card = n),
              w s S * ((∑ j ∈ Sᶜ, X n j) - r n)
              = (∑ j, X n j) / M * (∑ j, P s n j) - ∑ j, X n j * P s n j := by
            intro s n
            have e0 : ∀ S : Finset (Fin M), S.card = n → (∑ j ∈ Sᶜ, X n j) - r n
                = (∑ j, X n j) / M * n - ∑ j ∈ S, X n j := by
              intro S hS
              have h1 := Finset.sum_add_sum_compl S (X n)
              have h2 : r n = ((M:ℝ) - n) * ((∑ j, X n j) / M) := by
                rw [hr]
                congr 1
                simp only [hXd, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, mean]
                field_simp
              rw [h2, ← h1]
              field_simp
              ring
            have e1 : ∀ g : Fin M → ℝ, ∑ j, g j * P s n j
                = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => S.card = n),
                  w s S * ∑ j ∈ S, g j := by
              intro g
              simp only [hP, Finset.mul_sum]
              rw [Finset.sum_comm, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro S _
              split_ifs with h
              · simp only [h, and_true, mul_ite, mul_zero]
                rw [← Finset.sum_filter]
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
                apply Finset.sum_congr rfl
                intro j _; ring
              · simp [h]
            have e2 := e1 (fun _ => 1)
            simp only [one_mul] at e2
            rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro S hS
            have hS' : S.card = n := (Finset.mem_filter.mp hS).2
            rw [e0 S hS']
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS']
            ring
          -- Chebyshev
          have hcheb : ∀ x y : Fin M → ℝ, 2 * (M:ℝ) * ((∑ j, x j) / M * (∑ j, y j) - ∑ j, x j * y j)
              = -∑ i, ∑ j, (x i - x j) * (y i - y j) := by
            intro x y
            have : ∑ i, ∑ j, (x i - x j) * (y i - y j)
                = 2 * M * (∑ j, x j * y j) - 2 * ((∑ j, x j) * ∑ j, y j) := by
              have e : ∀ i j, (x i - x j) * (y i - y j)
                = x i * y i - x i * y j - y i * x j + x j * y j := by intros; ring
              simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
              ring
            rw [this]
            field_simp
            ring
          have hpair : ∀ s, 0 ≤ s → ∀ n i j, 0 ≤ (X n i - X n j) * (P s n i - P s n j) := by
            intro s hs n i j
            rcases lt_trichotomy i j with h | h | h
            · have h1 := hXm n i j h.le
              have h2 := hPm s hs n i j h
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            · subst h; simp
            · have h1 := hXm n j i h.le
              have h2 := hPm s hs n j i h
              exact mul_nonneg (by linarith) (by linarith)
          have hB : ∀ s, 0 ≤ s → ∀ n,
              (∑ j, X n j) / M * (∑ j, P s n j) - ∑ j, X n j * P s n j ≤ 0 := by
            intro s hs n
            have h1 := hcheb (X n) (P s n)
            have h2 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
              Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hpair s hs n i j))
            by_contra hcon
            push Not at hcon
            have := mul_pos (by linarith : (0:ℝ) < 2 * M) hcon
            linarith
          obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin M, a < b ∧ p a < p b := by
            obtain ⟨i, j, hij⟩ := hphet
            rcases lt_trichotomy i j with h | h | h
            · exact ⟨i, j, h, lt_of_le_of_ne (hpord h.le) hij⟩
            · subst h; exact absurd rfl hij
            · exact ⟨j, i, h, lt_of_le_of_ne (hpord h.le) (Ne.symm hij)⟩
          have hB1 : ∀ s, 0 < s →
              (∑ j, X 1 j) / M * (∑ j, P s 1 j) - ∑ j, X 1 j * P s 1 j < 0 := by
            intro s hs
            have h1 := hcheb (X 1) (P s 1)
            have hXab : X 1 a < X 1 b := by
              rw [hXd, hXd]
              have h2 : q a / ((M:ℝ) - 1) ≤ q b / ((M:ℝ) - 1) := by
                gcongr
                exact hqord hab.le
              push_cast
              linarith
            have h2 : 0 < ∑ i, ∑ j, (X 1 i - X 1 j) * (P s 1 i - P s 1 j) := by
              apply Finset.sum_pos'
              · intro i _
                exact Finset.sum_nonneg (fun j _ => hpair s hs.le 1 i j)
              · refine ⟨b, Finset.mem_univ _, ?_⟩
                apply Finset.sum_pos'
                · intro j _
                  exact hpair s hs.le 1 b j
                · refine ⟨a, Finset.mem_univ _, ?_⟩
                  have := hPs s hs a b hab hpab
                  exact mul_pos (by linarith) (by linarith)
            by_contra hcon
            push Not at hcon
            have := mul_nonneg (by linarith : (0:ℝ) ≤ 2 * M) hcon
            linarith
          have hneg : ∀ s, 0 < s → s < t → (∑ S, transition p (completeQ q) s ∅ S *
                  ((∑ j ∈ Sᶜ, (p j + (S.card : ℝ) * (q j / ((M:ℝ) - 1)))) - r S.card) *
                    (v (t - s) (S.card + 1) - v (t - s) S.card)) < 0 := by
            intro s hs hst
            have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin M))), S.card ∈ Finset.range (M+1) := by
              intro S _
              rw [Finset.mem_range]
              exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            have e : ∀ n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => S.card = n),
                transition p (completeQ q) s ∅ S *
                  ((∑ j ∈ Sᶜ, (p j + (S.card : ℝ) * (q j / ((M:ℝ) - 1)))) - r S.card) *
                    (v (t - s) (S.card + 1) - v (t - s) S.card)
                = ((∑ j, X n j) / M * (∑ j, P s n j) - ∑ j, X n j * P s n j) *
                  (v (t - s) (n + 1) - v (t - s) n) := by
              intro n
              rw [← hblock, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro S hS
              have hS' : S.card = n := (Finset.mem_filter.mp hS).2
              simp only [hS', hw, hXd]
            simp only [e]
            apply Finset.sum_neg'
            · intro n hn
              have hn' : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              exact mul_nonpos_of_nonpos_of_nonneg (hB s hs.le n) (hDnn n hn' _ (by linarith))
            · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
              exact mul_neg_of_neg_of_pos (hB1 s hs) (hDpos (M - 2) 1 (by omega) _ (by linarith))
          have hanti : StrictAntiOn
              (fun s => ∑ S, transition p (completeQ q) s ∅ S * v (t - s) S.card) (Set.Icc 0 t) := by
            apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
            · exact fun s _ => (hF p q s).continuousAt.continuousWithinAt
            · intro s hs
              rw [interior_Icc] at hs
              rw [(hF p q s).deriv]
              exact hneg s hs.1 hs.2
          have hfin := hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
          simp only at hfin
          rw [hFt, hF0] at hfin
          unfold expectedFraction
          rw [hhom]
          exact mul_lt_mul_of_pos_left hfin (by positivity)
