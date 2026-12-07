-- Prove2me | solution 1 for SinkhornHall.Supplement.theorem_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:02:02.287403+00:00
-- url     : https://prove2.me/submissions/86d0e34c-12a5-46c8-b0f4-9ce9d2a491ef

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Theorem 2.10 (convergence of the Sinkhorn sequence).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Theorem 2.10, p.9 (proof pp.8–9): "The sequence
(M_k, N_k) converges to a minimizer (M*, N*) of (2.7)."

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not assumed.
`(M_k, N_k)` is the Sinkhorn sequence (2.6); (2.7) is the minimization of `D(N‖M)` over
`M ∈ R`, `N ∈ C`.

**Formalization Note.** Convergence is entrywise (the product topology on `Matrix ι κ ℝ`); the
limit pair is asserted to exist and to satisfy `IsMinimizer27`. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    ∃ Mstar Nstar : Matrix ι κ ℝ, Tendsto (sinkhornM A r c) atTop (𝓝 Mstar) ∧
      Tendsto (sinkhornN A r c) atTop (𝓝 Nstar) ∧ IsMinimizer27 A r c Mstar Nstar := by
        classical
        obtain ⟨fs, hfs⟩ : ∃ fs : (ι × κ → ι ⊕ κ) → (ι × κ → ℝ) → ι ⊕ κ → ℝ,
            ∀ f U γ, fs f U γ = ∑ e, if f e = γ then U e else 0 := ⟨_, fun _ _ _ => rfl⟩
        obtain ⟨K, hK⟩ : ∃ K : (ι × κ → ℝ) → (ι × κ → ℝ) → ℝ,
            ∀ U V, K U V = ∑ e, U e * Real.log (U e / V e) := ⟨_, fun _ _ => rfl⟩
        have hexp : ∀ (f : ι × κ → ι ⊕ κ) (W : ι × κ → ℝ) (ψ : ι ⊕ κ → ℝ),
            ∑ e, W e * ψ (f e) = ∑ γ, fs f W γ * ψ γ := by
          intro f W ψ
          simp only [hfs, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [ite_mul]
        have hfsall : ∀ (f : ι × κ → ι ⊕ κ) (U V : ι × κ → ℝ),
            (∀ e, fs f U (f e) = fs f V (f e)) → ∀ γ, fs f U γ = fs f V γ := by
          intro f U V hUV γ
          by_cases hγ : ∃ e, f e = γ
          · obtain ⟨e, rfl⟩ := hγ; exact hUV e
          · push Not at hγ
            rw [hfs, hfs, Finset.sum_eq_zero (fun e _ => if_neg (hγ e)),
              Finset.sum_eq_zero (fun e _ => if_neg (hγ e))]
        have hfib : ∀ (f : ι × κ → ι ⊕ κ) (U V : ι × κ → ℝ), (∀ e, fs f U (f e) = fs f V (f e)) →
            ∀ ψ : ι ⊕ κ → ℝ, ∑ e, U e * ψ (f e) = ∑ e, V e * ψ (f e) := by
          intro f U V hUV ψ
          rw [hexp, hexp]; exact Finset.sum_congr rfl fun γ _ => by rw [hfsall f U V hUV γ]
        have hsumfs : ∀ (f : ι × κ → ι ⊕ κ) (W : ι × κ → ℝ), ∑ γ, fs f W γ = ∑ e, W e := by
          intro f W; have := hexp f W (fun _ => 1); simpa using this.symm
        have hmass : ∀ (f : ι × κ → ι ⊕ κ) (U V : ι × κ → ℝ), (∀ e, fs f U (f e) = fs f V (f e)) →
            ∑ e, U e = ∑ e, V e := by
          intro f U V hUV
          have := hfib f U V hUV (fun _ => 1)
          simpa using this
        have hfs_n : ∀ (f : ι × κ → ι ⊕ κ) (a : ι ⊕ κ → ℝ) (U : ι × κ → ℝ) (e : ι × κ),
            fs f U (f e) ≠ 0 → fs f (fun e => a (f e) / fs f U (f e) * U e) (f e) = a (f e) := by
          intro f a U e hne
          have : fs f (fun e => a (f e) / fs f U (f e) * U e) (f e)
              = a (f e) / fs f U (f e) * fs f U (f e) := by
            rw [hfs, hfs, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e' _ => ?_
            split_ifs with h1
            · rw [h1, hfs]
            · simp
          rw [this, div_mul_cancel₀ _ hne]
        have hfs_nonneg : ∀ (f : ι × κ → ι ⊕ κ) (U : ι × κ → ℝ) (γ : ι ⊕ κ), (∀ e, 0 ≤ U e) →
            0 ≤ fs f U γ := by
          intro f U γ hU
          rw [hfs]; exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hU]
        have hle_fs : ∀ (f : ι × κ → ι ⊕ κ) (U : ι × κ → ℝ) (e : ι × κ), (∀ e, 0 ≤ U e) →
            U e ≤ fs f U (f e) := by
          intro f U e hU
          rw [hfs]
          have := Finset.single_le_sum (f := fun e' => if f e' = f e then U e' else 0)
            (fun e' _ => by split_ifs <;> simp [hU]) (Finset.mem_univ e)
          simpa using this
        have hxlog : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (0 < x → 0 < y) → x - y ≤ x * Real.log (x / y) := by
          intro x y hx hy hxy
          rcases hx.lt_or_eq with hx' | hx'
          · have hy' := hxy hx'
            have := Real.one_sub_inv_le_log_of_pos (div_pos hx' hy')
            rw [inv_div] at this
            have h2 : x * (1 - y / x) = x - y := by field_simp
            nlinarith [mul_le_mul_of_nonneg_left this hx'.le]
          · rw [← hx']; simp; exact hy
        have hsq : ∀ x y : ℝ, 0 ≤ x → 0 < y → (√x - √y)^2 ≤ x * Real.log (x / y) - x + y := by
          intro x y hx hy
          rcases hx.lt_or_eq with hx' | hx'
          · have hs := Real.sqrt_pos.2 hx'
            have ht := Real.sqrt_pos.2 hy
            have hxx := Real.sq_sqrt hx
            have hyy := Real.sq_sqrt hy.le
            have hl : 1 - √y / √x ≤ Real.log (√x / √y) := by
              have := Real.one_sub_inv_le_log_of_pos (div_pos hs ht); rwa [inv_div] at this
            have hl2 : Real.log (√x / √y) = Real.log (x / y) / 2 := by
              rw [← Real.sqrt_div hx, Real.log_sqrt (div_nonneg hx hy.le)]
            have h3 : x * (1 - √y / √x) = x - √x * √y := by
              field_simp
              nlinarith
            have h4 := mul_le_mul_of_nonneg_left hl hx
            rw [hl2, h3] at h4
            nlinarith
          · rw [← hx']; simp; rw [Real.sq_sqrt hy.le]
        have hK0 : ∀ U V : ι × κ → ℝ, (∀ e, 0 ≤ U e) → (∀ e, 0 ≤ V e) → (∀ e, 0 < U e → 0 < V e) →
            ∑ e, U e = ∑ e, V e → 0 ≤ K U V := by
          intro U V hU hV hUV hs
          rw [hK]
          have := Finset.sum_le_sum
            (fun e (_ : e ∈ Finset.univ) => hxlog (U e) (V e) (hU e) (hV e) (hUV e))
          rw [Finset.sum_sub_distrib, hs, sub_self] at this
          exact this
        have hKself : ∀ U, K U U = 0 := by
          intro U; rw [hK]; refine Finset.sum_eq_zero fun e _ => ?_
          by_cases h0 : U e = 0
          · simp [h0]
          · simp [div_self h0]
        have key : ∀ (g h : ι × κ → ι ⊕ κ) (a : ι ⊕ κ → ℝ) (B : ι × κ → ℝ) (X Y : ℕ → ι × κ → ℝ),
            (∀ γ, 0 < a γ) → (∀ e, 0 ≤ B e) →
            (∀ e, ∃ e', g e' = g e ∧ 0 < B e') → (∀ e, ∃ e', h e' = h e ∧ 0 < B e') →
            (∀ e, X 0 e = a (g e) / fs g B (g e) * B e) →
            (∀ k e, Y k e = a (h e) / fs h (X k) (h e) * X k e) →
            (∀ k e, X (k+1) e = a (g e) / fs g (Y k) (g e) * Y k e) →
            ∃ Xs Ys : ι × κ → ℝ, Tendsto X atTop (𝓝 Xs) ∧
              (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 Ys)) ∧
              (∀ e, 0 ≤ Xs e) ∧ (∀ e, B e = 0 → Xs e = 0) ∧ (∀ e, fs g Xs (g e) = a (g e)) ∧
              (∀ e, 0 ≤ Ys e) ∧ (∀ e, B e = 0 → Ys e = 0) ∧ (∀ e, fs h Ys (h e) = a (h e)) ∧
              (∀ e, 0 < Xs e → 0 < Ys e) ∧
              ∀ N M : ι × κ → ℝ, (∀ e, 0 ≤ N e) → (∀ e, 0 < N e → 0 < B e) →
                (∀ e, fs g N (g e) = a (g e)) →
                (∀ e, 0 ≤ M e) → (∀ e, fs h M (h e) = a (h e)) → (∀ e, 0 < N e → 0 < M e) →
                K Xs Ys ≤ K N M := by
          intro g h a B X Y ha hB hgB hhB hX0 hY hX
          have hfpos : ∀ (f : ι × κ → ι ⊕ κ), (∀ e, ∃ e', f e' = f e ∧ 0 < B e') →
              ∀ U : ι × κ → ℝ, (∀ e, 0 ≤ U e) → (∀ e, 0 < U e ↔ 0 < B e) →
              ∀ e, 0 < fs f U (f e) := by
            intro f hf U hU0 hUB e
            obtain ⟨e', he', hBe'⟩ := hf e
            rw [hfs]
            exact Finset.sum_pos' (fun i _ => by split_ifs <;> simp [hU0])
              ⟨e', Finset.mem_univ _, by rw [if_pos he']; exact (hUB e').2 hBe'⟩
          have hgood : ∀ (f : ι × κ → ι ⊕ κ), (∀ e, ∃ e', f e' = f e ∧ 0 < B e') →
              ∀ U : ι × κ → ℝ, (∀ e, 0 ≤ U e) → (∀ e, 0 < U e ↔ 0 < B e) →
              (∀ e, 0 ≤ a (f e) / fs f U (f e) * U e) ∧
              (∀ e, 0 < a (f e) / fs f U (f e) * U e ↔ 0 < B e) := by
            intro f hf U hU0 hUB
            have hp := hfpos f hf U hU0 hUB
            refine ⟨fun e => mul_nonneg (div_pos (ha _) (hp e)).le (hU0 e), fun e => ?_⟩
            rw [← hUB e]
            constructor
            · intro h1
              exact pos_of_mul_pos_right h1 (div_pos (ha _) (hp e)).le
            · intro h1; exact mul_pos (div_pos (ha _) (hp e)) h1
          have hXY : ∀ k, ((∀ e, 0 ≤ X k e) ∧ (∀ e, 0 < X k e ↔ 0 < B e)) ∧
              ((∀ e, 0 ≤ Y k e) ∧ (∀ e, 0 < Y k e ↔ 0 < B e)) := by
            intro k
            induction k with
            | zero =>
              have h0 : (∀ e, 0 ≤ X 0 e) ∧ (∀ e, 0 < X 0 e ↔ 0 < B e) := by
                have := hgood g hgB B hB (fun e => Iff.rfl)
                simp only [hX0]; exact this
              refine ⟨h0, ?_⟩
              have := hgood h hhB (X 0) h0.1 h0.2
              simp only [hY]; exact this
            | succ k ih =>
              have h1 : (∀ e, 0 ≤ X (k+1) e) ∧ (∀ e, 0 < X (k+1) e ↔ 0 < B e) := by
                have := hgood g hgB (Y k) ih.2.1 ih.2.2
                simp only [hX]; exact this
              refine ⟨h1, ?_⟩
              have := hgood h hhB (X (k+1)) h1.1 h1.2
              simp only [hY]; exact this
          have hqpos : ∀ k e, 0 < fs g (Y k) (g e) :=
            fun k e => hfpos g hgB (Y k) (hXY k).2.1 (hXY k).2.2 e
          have hppos : ∀ k e, 0 < fs h (X k) (h e) :=
            fun k e => hfpos h hhB (X k) (hXY k).1.1 (hXY k).1.2 e
          have hfsX : ∀ k e, fs g (X k) (g e) = a (g e) := by
            intro k e
            cases k with
            | zero =>
              have : X 0 = fun e => a (g e) / fs g B (g e) * B e := funext hX0
              rw [this]; exact hfs_n g a B e (hfpos g hgB B hB (fun _ => Iff.rfl) e).ne'
            | succ k =>
              have : X (k+1) = fun e => a (g e) / fs g (Y k) (g e) * Y k e := funext (hX k)
              rw [this]; exact hfs_n g a (Y k) e (hqpos k e).ne'
          have hfsY : ∀ k e, fs h (Y k) (h e) = a (h e) := by
            intro k e
            have : Y k = fun e => a (h e) / fs h (X k) (h e) * X k e := funext (hY k)
            rw [this]; exact hfs_n h a (X k) e (hppos k e).ne'
          have hratio : ∀ k e, X (k+1) e * Real.log (X (k+1) e / Y k e)
              = X (k+1) e * Real.log (a (g e) / fs g (Y k) (g e)) := by
            intro k e
            rcases ((hXY k).2.1 e).lt_or_eq with hpos | hzero
            · rw [hX k e, mul_div_assoc, div_self hpos.ne', mul_one]
            · rw [hX k e, ← hzero]; simp
          have hpyth : ∀ (N : ι × κ → ℝ), (∀ e, 0 ≤ N e) → (∀ e, 0 < N e → 0 < B e) →
              (∀ e, fs g N (g e) = a (g e)) →
              ∀ k, K N (Y k) = K N (X (k+1)) + K (X (k+1)) (Y k) := by
            intro N hN0 hNB hNfs k
            have h1 : ∀ e, N e * Real.log (N e / Y k e) = N e * Real.log (N e / X (k+1) e)
                + N e * Real.log (a (g e) / fs g (Y k) (g e)) := by
              intro e
              rcases (hN0 e).lt_or_eq with hpos | hzero
              · have hBe := hNB e hpos
                have hYe := ((hXY k).2.2 e).2 hBe
                have hq := hqpos k e
                have hag := ha (g e)
                rw [hX k e, ← mul_add]
                congr 1
                rw [← Real.log_mul (by positivity) (by positivity)]
                congr 1
                field_simp
              · rw [← hzero]; simp
            rw [hK, hK, hK, Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib,
              Finset.sum_congr rfl (fun e _ => hratio k e)]
            congr 1
            exact hfib g N (X (k+1)) (fun e => by rw [hNfs, hfsX])
              (fun γ => Real.log (a γ / fs g (Y k) γ))
          have hfour : ∀ (N M : ι × κ → ℝ), (∀ e, 0 ≤ N e) → (∀ e, 0 < N e → 0 < B e) →
              (∀ e, fs g N (g e) = a (g e)) →
              (∀ e, 0 ≤ M e) → (∀ e, fs h M (h e) = a (h e)) → (∀ e, 0 < N e → 0 < M e) →
              ∀ k, K N (Y k) ≤ K N M + K N (X k) := by
            intro N M hN0 hNB hNfs hM0 hMfs hNM k
            have h1 : ∀ e, N e * Real.log (N e / Y k e) ≤ N e * Real.log (N e / X k e)
                + N e * Real.log (N e / M e) - N e + M e * (fs h (X k) (h e) / a (h e)) := by
              intro e
              have hp := hppos k e
              have hah := ha (h e)
              rcases (hN0 e).lt_or_eq with hpos | hzero
              · have hBe := hNB e hpos
                have hXe := ((hXY k).1.2 e).2 hBe
                have hMe := hNM e hpos
                have hu : 0 < fs h (X k) (h e) / a (h e) := div_pos hp hah
                have key1 := hxlog (N e) (M e * (fs h (X k) (h e) / a (h e))) hpos.le (by positivity)
                  (fun _ => by positivity)
                have e1 : Real.log (N e / Y k e) = Real.log (N e / X k e)
                    + Real.log (fs h (X k) (h e) / a (h e)) := by
                  rw [← Real.log_mul (by positivity) (by positivity), hY k e]; congr 1
                  field_simp
                have e2 : Real.log (N e / (M e * (fs h (X k) (h e) / a (h e))))
                    = Real.log (N e / M e) - Real.log (fs h (X k) (h e) / a (h e)) := by
                  rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
                rw [e1, mul_add]; rw [e2, mul_sub] at key1; linarith
              · rw [← hzero]; simp only [zero_mul, zero_add, sub_zero]
                exact mul_nonneg (hM0 e) (div_pos hp hah).le
            have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => h1 e)
            have hm1 : ∑ e, M e * (fs h (X k) (h e) / a (h e)) = ∑ e, X k e := by
              have := hfib h M (Y k) (fun e => by rw [hMfs, hfsY]) (fun γ => fs h (X k) γ / a γ)
              rw [this]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hY k e]; field_simp [(hppos k e).ne', (ha (h e)).ne']
            have hm2 : ∑ e, N e = ∑ e, X k e := hmass g N (X k) (fun e => by rw [hNfs, hfsX])
            rw [hK, hK, hK]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
            linarith
          have hL : ∀ k, K (X (k+1+1)) (Y (k+1)) ≤ K (X (k+1)) (Y k) := by
            intro k
            have hN0 := (hXY (k+1)).1.1
            have hNB : ∀ e, 0 < X (k+1) e → 0 < B e := fun e he => ((hXY (k+1)).1.2 e).1 he
            have hNfs := hfsX (k+1)
            have e1 := hpyth (X (k+1)) hN0 hNB hNfs (k+1)
            have e2 := hfour (X (k+1)) (Y k) hN0 hNB hNfs (hXY k).2.1 (hfsY k)
              (fun e he => ((hXY k).2.2 e).2 (hNB e he)) (k+1)
            have e3 := hK0 (X (k+1)) (X (k+1+1)) hN0 (hXY (k+1+1)).1.1
              (fun e he => ((hXY (k+1+1)).1.2 e).2 (hNB e he))
              (hmass g _ _ (fun e => by rw [hfsX, hfsX]))
            rw [hKself] at e2
            linarith
          have hLanti : Antitone (fun k => K (X (k+1)) (Y k)) := antitone_nat_of_succ_le hL
          have hLform : ∀ k, K (X (k+1)) (Y k)
              = ∑ γ, fs g (X 0) γ * Real.log (a γ / fs g (Y k) γ) := by
            intro k
            rw [hK, Finset.sum_congr rfl (fun e _ => hratio k e)]
            rw [hexp g (X (k+1)) (fun γ => Real.log (a γ / fs g (Y k) γ))]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [hfsall g (X (k+1)) (X 0) (fun e => by rw [hfsX, hfsX])]
          have hterm : ∀ k γ, - fs g (Y k) γ ≤ fs g (X 0) γ * Real.log (a γ / fs g (Y k) γ) := by
            intro k γ
            by_cases hγ : ∃ e, g e = γ
            · obtain ⟨e, rfl⟩ := hγ
              rw [hfsX 0 e]
              have := hxlog (a (g e)) (fs g (Y k) (g e)) (ha _).le (hqpos k e).le (fun _ => hqpos k e)
              linarith [ha (g e)]
            · push Not at hγ
              have h0 : fs g (X 0) γ = 0 := by
                rw [hfs]; exact Finset.sum_eq_zero fun e _ => if_neg (hγ e)
              rw [h0, zero_mul, neg_nonpos]; exact hfs_nonneg g (Y k) γ (hXY k).2.1
          have hqlow : ∀ e, ∃ δ > 0, ∀ k, δ ≤ fs g (Y k) (g e) := by
            intro e0
            refine ⟨a (g e0) / Real.exp ((K (X (0+1)) (Y 0) + ∑ e, Y 0 e) / a (g e0)),
              div_pos (ha _) (Real.exp_pos _), fun k => ?_⟩
            have hLk : K (X (k+1)) (Y k) ≤ K (X (0+1)) (Y 0) := hLanti (Nat.zero_le k)
            rw [hLform k] at hLk
            have hsplit := Finset.add_sum_erase Finset.univ
              (fun γ => fs g (X 0) γ * Real.log (a γ / fs g (Y k) γ)) (Finset.mem_univ (g e0))
            have hrest : -∑ γ, fs g (Y k) γ ≤ ∑ γ ∈ Finset.univ.erase (g e0),
                fs g (X 0) γ * Real.log (a γ / fs g (Y k) γ) := by
              calc -∑ γ, fs g (Y k) γ ≤ -∑ γ ∈ Finset.univ.erase (g e0), fs g (Y k) γ := by
                    rw [neg_le_neg_iff]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                      (fun γ _ _ => hfs_nonneg g (Y k) γ (hXY k).2.1)
                _ = ∑ γ ∈ Finset.univ.erase (g e0), -fs g (Y k) γ := by rw [Finset.sum_neg_distrib]
                _ ≤ _ := Finset.sum_le_sum fun γ _ => hterm k γ
            have hYsum : ∑ γ, fs g (Y k) γ = ∑ e, Y 0 e := by
              rw [hsumfs]; exact hmass h (Y k) (Y 0) (fun e => by rw [hfsY, hfsY])
            rw [hfsX 0 e0] at hsplit
            have hq := hqpos k e0
            have hag := ha (g e0)
            have hmain : a (g e0) * Real.log (a (g e0) / fs g (Y k) (g e0))
                ≤ K (X (0+1)) (Y 0) + ∑ e, Y 0 e := by linarith
            have hlog : Real.log (a (g e0) / fs g (Y k) (g e0))
                ≤ (K (X (0+1)) (Y 0) + ∑ e, Y 0 e) / a (g e0) := by
              rw [le_div_iff₀ hag]; linarith
            rw [Real.log_le_iff_le_exp (div_pos hag hq), div_le_iff₀ hq] at hlog
            rw [div_le_iff₀ (Real.exp_pos _)]; linarith
          set bnd : ι × κ → ℝ := fun e => a (g e) + a (h e) with hbnd
          have hXb : ∀ k e, X k e ≤ bnd e := fun k e => by
            have := hle_fs g (X k) e (hXY k).1.1; rw [hfsX] at this; simp only [hbnd]
            linarith [ha (h e)]
          have hYb : ∀ k e, Y k e ≤ bnd e := fun k e => by
            have := hle_fs h (Y k) e (hXY k).2.1; rw [hfsY] at this; simp only [hbnd]
            linarith [ha (g e)]
          obtain ⟨p, -, φ, hφ, hlim⟩ :=
            (isCompact_Icc.prod isCompact_Icc :
              IsCompact (Set.Icc (0 : ι × κ → ℝ) bnd ×ˢ Set.Icc (0 : ι × κ → ℝ) bnd)).tendsto_subseq
              (x := fun k => (X (k+1), Y k))
              (fun k => ⟨⟨fun e => (hXY (k+1)).1.1 e, fun e => hXb (k+1) e⟩,
                ⟨fun e => (hXY k).2.1 e, fun e => hYb k e⟩⟩)
          have hXl : ∀ e, Tendsto (fun l => X (φ l + 1) e) atTop (𝓝 (p.1 e)) := fun e =>
            tendsto_pi_nhds.1 ((continuous_fst.tendsto p).comp hlim) e
          have hYlim : Tendsto (Y ∘ φ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
          have hYl : ∀ e, Tendsto (fun l => Y (φ l) e) atTop (𝓝 (p.2 e)) := fun e =>
            tendsto_pi_nhds.1 hYlim e
          have hlimfs : ∀ (f : ι × κ → ι ⊕ κ) (U : ℕ → ι × κ → ℝ) (U0 : ι × κ → ℝ),
              (∀ e, Tendsto (fun l => U l e) atTop (𝓝 (U0 e))) →
              ∀ γ, Tendsto (fun l => fs f (U l) γ) atTop (𝓝 (fs f U0 γ)) := by
            intro f U U0 hU γ
            simp only [hfs]
            apply tendsto_finsetSum; intro e _
            split_ifs
            · exact hU e
            · exact tendsto_const_nhds
          have hzero_of : ∀ (U : ι × κ → ℝ), (∀ e, 0 ≤ U e) → (∀ e, 0 < U e ↔ 0 < B e) →
              ∀ e, B e = 0 → U e = 0 := by
            intro U hU0 hUB e hBe
            refine le_antisymm (not_lt.1 fun h' => ?_) (hU0 e)
            have := (hUB e).1 h'; rw [hBe] at this; exact lt_irrefl _ this
          have hXs0 : ∀ e, 0 ≤ p.1 e := fun e => ge_of_tendsto' (hXl e) (fun l => (hXY _).1.1 e)
          have hYs0 : ∀ e, 0 ≤ p.2 e := fun e => ge_of_tendsto' (hYl e) (fun l => (hXY _).2.1 e)
          have hXsB : ∀ e, B e = 0 → p.1 e = 0 := fun e hBe => by
            refine tendsto_nhds_unique (hXl e) ?_
            simp only [hzero_of _ (hXY _).1.1 (hXY _).1.2 e hBe]; exact tendsto_const_nhds
          have hYsB : ∀ e, B e = 0 → p.2 e = 0 := fun e hBe => by
            refine tendsto_nhds_unique (hYl e) ?_
            simp only [hzero_of _ (hXY _).2.1 (hXY _).2.2 e hBe]; exact tendsto_const_nhds
          have hXsfs : ∀ e, fs g p.1 (g e) = a (g e) := fun e => by
            refine tendsto_nhds_unique (hlimfs g _ _ hXl (g e)) ?_
            simp only [hfsX]; exact tendsto_const_nhds
          have hYsfs : ∀ e, fs h p.2 (h e) = a (h e) := fun e => by
            refine tendsto_nhds_unique (hlimfs h _ _ hYl (h e)) ?_
            simp only [hfsY]; exact tendsto_const_nhds
          have hqs : ∀ e, 0 < fs g p.2 (g e) := by
            intro e; obtain ⟨δ, hδ, hδk⟩ := hqlow e
            exact lt_of_lt_of_le hδ (ge_of_tendsto' (hlimfs g _ _ hYl (g e)) (fun l => hδk (φ l)))
          have hXsY : ∀ e, p.1 e = a (g e) / fs g p.2 (g e) * p.2 e := by
            intro e
            refine tendsto_nhds_unique (hXl e) ?_
            simp only [hX]
            exact (tendsto_const_nhds.div (hlimfs g _ _ hYl (g e)) (hqs e).ne').mul (hYl e)
          have hXsYs : ∀ e, 0 < p.1 e → 0 < p.2 e := by
            intro e he; rw [hXsY] at he
            exact pos_of_mul_pos_right he (div_pos (ha _) (hqs e)).le
          have hKs : K p.1 p.2 = ∑ e, p.1 e * Real.log (a (g e) / fs g p.2 (g e)) := by
            rw [hK]; refine Finset.sum_congr rfl fun e _ => ?_
            rcases (hYs0 e).lt_or_eq with h1 | h1
            · rw [hXsY e, mul_div_assoc, div_self h1.ne', mul_one]
            · rw [hXsY e, ← h1]; simp
          have hKlim : Tendsto (fun l => K (X (φ l + 1)) (Y (φ l))) atTop (𝓝 (K p.1 p.2)) := by
            rw [hKs]; simp only [hK, hratio]
            apply tendsto_finsetSum; intro e _
            exact (hXl e).mul ((tendsto_const_nhds.div (hlimfs g _ _ hYl (g e)) (hqs e).ne').log
              (div_pos (ha _) (hqs e)).ne')
          have hKle : ∀ k, K p.1 p.2 ≤ K (X (k+1)) (Y k) := by
            intro k
            refine le_of_tendsto hKlim ?_
            filter_upwards [eventually_ge_atTop k] with l hl
            exact hLanti (le_trans hl (hφ.id_le l))
          have hiter : ∀ (N M : ι × κ → ℝ), (∀ e, 0 ≤ N e) → (∀ e, 0 < N e → 0 < B e) →
              (∀ e, fs g N (g e) = a (g e)) →
              (∀ e, 0 ≤ M e) → (∀ e, fs h M (h e) = a (h e)) → (∀ e, 0 < N e → 0 < M e) →
              ∀ k, K N (X (k+1)) ≤ K N (X k) + K N M - K (X (k+1)) (Y k) := by
            intro N M hN0 hNB hNfs hM0 hMfs hNM k
            have := hpyth N hN0 hNB hNfs k
            have := hfour N M hN0 hNB hNfs hM0 hMfs hNM k
            linarith
          have hKN0 : ∀ (N : ι × κ → ℝ), (∀ e, 0 ≤ N e) → (∀ e, 0 < N e → 0 < B e) →
              (∀ e, fs g N (g e) = a (g e)) → ∀ n, 0 ≤ K N (X n) := fun N hN0 hNB hNfs n =>
            hK0 N (X n) hN0 (hXY n).1.1 (fun e he => ((hXY n).1.2 e).2 (hNB e he))
              (hmass g N (X n) (fun e => by rw [hNfs, hfsX]))
          have hXsN : ∀ e, 0 < p.1 e → 0 < B e := fun e he => by
            by_contra hB'; push Not at hB'
            have := hXsB e (le_antisymm hB' (hB e)); linarith
          have hd : ∀ k, K p.1 (X (k+1)) ≤ K p.1 (X k) := fun k => by
            have := hiter p.1 p.2 hXs0 hXsN hXsfs hYs0 hYsfs hXsYs k; have := hKle k; linarith
          have hdanti : Antitone (fun k => K p.1 (X k)) := antitone_nat_of_succ_le hd
          have hd0 := hKN0 p.1 hXs0 hXsN hXsfs
          have hdlim : Tendsto (fun l => K p.1 (X (φ l + 1))) atTop (𝓝 0) := by
            rw [← hKself p.1]; simp only [hK]
            apply tendsto_finsetSum; intro e _
            by_cases h0 : p.1 e = 0
            · simp only [h0, zero_mul]; exact tendsto_const_nhds
            · exact tendsto_const_nhds.mul ((tendsto_const_nhds.div (hXl e) h0).log (div_ne_zero h0 h0))
          have hdto : Tendsto (fun k => K p.1 (X k)) atTop (𝓝 0) := by
            rw [tendsto_order]
            refine ⟨fun b hb => Eventually.of_forall fun k => lt_of_lt_of_le hb (hd0 k), fun b hb => ?_⟩
            obtain ⟨l, hl⟩ := (hdlim.eventually_lt_const hb).exists
            filter_upwards [eventually_ge_atTop (φ l + 1)] with k hk
            exact lt_of_le_of_lt (hdanti hk) hl
          have hsqb : ∀ k e, (√(p.1 e) - √(X k e))^2 ≤ K p.1 (X k) := by
            intro k e
            have hterm2 : ∀ e, (√(p.1 e) - √(X k e))^2
                ≤ p.1 e * Real.log (p.1 e / X k e) - p.1 e + X k e := by
              intro e
              rcases ((hXY k).1.1 e).lt_or_eq with h1 | h1
              · exact hsq _ _ (hXs0 e) h1
              · have : p.1 e = 0 := by
                  by_contra hne
                  have := ((hXY k).1.2 e).2 (hXsN e (lt_of_le_of_ne (hXs0 e) (Ne.symm hne)))
                  linarith
                rw [this, ← h1]; simp
            have hs := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hterm2 e
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
            have hm := hmass g p.1 (X k) (fun e => by rw [hXsfs, hfsX])
            have := Finset.single_le_sum (fun e _ => sq_nonneg (√(p.1 e) - √(X k e))) (Finset.mem_univ e)
            rw [hK]
            linarith
          have hXconv : Tendsto X atTop (𝓝 p.1) := by
            rw [tendsto_pi_nhds]; intro e
            have h1 : Tendsto (fun k => √(X k e) - √(p.1 e)) atTop (𝓝 0) := by
              refine squeeze_zero_norm (a := fun k => √(K p.1 (X k))) (fun k => ?_) (by simpa using hdto.sqrt)
              rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              apply Real.sqrt_le_sqrt
              have := hsqb k e
              nlinarith
            have h2 : Tendsto (fun k => √(X k e)) atTop (𝓝 (√(p.1 e))) := by
              have := h1.add_const (√(p.1 e)); simpa using this
            have h3 := h2.pow 2
            rw [Real.sq_sqrt (hXs0 e)] at h3
            exact h3.congr (fun k => Real.sq_sqrt ((hXY k).1.1 e))
          refine ⟨p.1, p.2, hXconv, ⟨φ, hφ, hYlim⟩, hXs0, hXsB, hXsfs, hYs0, hYsB, hYsfs, hXsYs, ?_⟩
          intro N M hN0 hNB hNfs hM0 hMfs hNM
          by_contra hlt; push Not at hlt
          have hδ : 0 < K p.1 p.2 - K N M := by linarith
          have hdec : ∀ n : ℕ, K N (X n) ≤ K N (X 0) - n * (K p.1 p.2 - K N M) := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              have := hiter N M hN0 hNB hNfs hM0 hMfs hNM n; have := hKle n; push_cast; linarith
          obtain ⟨n, hn⟩ := exists_nat_gt (K N (X 0) / (K p.1 p.2 - K N M))
          have h1 := hdec n; have h2 := hKN0 N hN0 hNB hNfs n
          rw [div_lt_iff₀ hδ] at hn; linarith
        have hrowsum : ∀ (U : ι × κ → ℝ) (i : ι),
            fs (fun e => Sum.inl e.1) U (Sum.inl i) = ∑ j, U (i, j) := by
          intro U i; rw [hfs, Fintype.sum_prod_type]; simp
        have hcolsum : ∀ (U : ι × κ → ℝ) (j : κ),
            fs (fun e => Sum.inr e.2) U (Sum.inr j) = ∑ i, U (i, j) := by
          intro U j; rw [hfs, Fintype.sum_prod_type]; simp
        have haS : ∀ γ, 0 < Sum.elim r c γ := by intro γ; cases γ <;> simp [hr, hc]
        obtain ⟨Xs, Ys, hXc, ⟨φ, hφ, hYφ⟩, hXs0, hXsB, hXsfs, hYs0, hYsB, hYsfs, hXsYs, hmin⟩ :=
          key (fun e => Sum.inr e.2) (fun e => Sum.inl e.1) (Sum.elim r c) (fun e => A e.1 e.2)
            (fun k e => sinkhornN A r c k e.1 e.2) (fun k e => sinkhornM A r c k e.1 e.2)
            haS (fun e => hA _ _)
            (fun e => by obtain ⟨i, hi⟩ := hcol e.2; exact ⟨(i, e.2), rfl, hi⟩)
            (fun e => by obtain ⟨j, hj⟩ := hrow e.1; exact ⟨(e.1, j), rfl, hj⟩)
            (fun e => by simp only [hcolsum, Sum.elim_inr]; rfl)
            (fun k e => by simp only [hrowsum, Sum.elim_inl]; rfl)
            (fun k e => by simp only [hcolsum, Sum.elim_inr]; rfl)
        have hB'0 : ∀ e : ι × κ, 0 ≤ colNormMat c A e.1 e.2 := fun e =>
          mul_nonneg (div_nonneg (hc _).le (Finset.sum_nonneg fun i _ => hA _ _)) (hA _ _)
        have hB'pos : ∀ i j, 0 < A i j → 0 < colNormMat c A i j := by
          intro i j hij
          have : A i j ≤ ∑ i', A i' j :=
            Finset.single_le_sum (f := fun i' => A i' j) (fun i' _ => hA _ _) (Finset.mem_univ i)
          exact mul_pos (div_pos (hc _) (by linarith)) hij
        obtain ⟨Ms, -, hMc, -⟩ :=
          key (fun e => Sum.inl e.1) (fun e => Sum.inr e.2) (Sum.elim r c)
            (fun e => colNormMat c A e.1 e.2)
            (fun k e => sinkhornM A r c k e.1 e.2) (fun k e => sinkhornN A r c (k+1) e.1 e.2)
            haS hB'0
            (fun e => by obtain ⟨j, hj⟩ := hrow e.1; exact ⟨(e.1, j), rfl, hB'pos _ _ hj⟩)
            (fun e => by obtain ⟨i, hi⟩ := hcol e.2; exact ⟨(i, e.2), rfl, hB'pos _ _ hi⟩)
            (fun e => by simp only [hrowsum, Sum.elim_inl]; rfl)
            (fun k e => by simp only [hcolsum, Sum.elim_inr]; rfl)
            (fun k e => by simp only [hrowsum, Sum.elim_inl]; rfl)
        have hMsYs : Ms = Ys := tendsto_nhds_unique (hMc.comp hφ.tendsto_atTop) hYφ
        subst hMsYs
        refine ⟨fun i j => Ms (i, j), fun i j => Xs (i, j), ?_, ?_, ?_⟩
        · exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 hMc (i, j)
        · exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 hXc (i, j)
        refine ⟨⟨⟨fun i j hij => hYsB (i, j) hij, fun i j _ => hYs0 (i, j)⟩, fun i => ?_⟩,
          ⟨⟨fun i j hij => hXsB (i, j) hij, fun i j _ => hXs0 (i, j)⟩, fun j => ?_⟩, ?_⟩
        · obtain ⟨j, hj⟩ := hrow i
          have := hYsfs (i, j); simp only [hrowsum, Sum.elim_inl] at this; exact this
        · obtain ⟨i, hi⟩ := hcol j
          have := hXsfs (i, j); simp only [hcolsum, Sum.elim_inr] at this; exact this
        · intro M' hM' N' hN'
          have hM'0 : ∀ e : ι × κ, 0 ≤ M' e.1 e.2 := fun e => by
            rcases (hA e.1 e.2).lt_or_eq with h | h
            · exact hM'.1.2 _ _ h
            · exact le_of_eq (hM'.1.1 _ _ h.symm).symm
          have hN'0 : ∀ e : ι × κ, 0 ≤ N' e.1 e.2 := fun e => by
            rcases (hA e.1 e.2).lt_or_eq with h | h
            · exact hN'.1.2 _ _ h
            · exact le_of_eq (hN'.1.1 _ _ h.symm).symm
          have hN'B : ∀ e : ι × κ, 0 < N' e.1 e.2 → 0 < A e.1 e.2 := fun e he => by
            rcases (hA e.1 e.2).lt_or_eq with h | h
            · exact h
            · rw [hN'.1.1 _ _ h.symm] at he; exact absurd he (lt_irrefl _)
          unfold matKL SinkhornHall.klDiv
          rw [if_neg]
          · split_ifs with hcond
            · exact le_top
            · push Not at hcond
              rw [EReal.coe_le_coe_iff]
              have := hmin (fun e => N' e.1 e.2) (fun e => M' e.1 e.2) hN'0 hN'B
                (fun e => by simp only [hcolsum, Sum.elim_inr]; exact hN'.2 e.2)
                hM'0 (fun e => by simp only [hrowsum, Sum.elim_inl]; exact hM'.2 e.1)
                (fun e he => lt_of_le_of_ne (hM'0 e) (fun h0 => absurd (hcond e h0.symm) (not_le.2 he)))
              rw [hK, hK] at this; exact this
          · rintro ⟨e, h1, h2⟩
            exact (hXsYs e h2).ne' h1
