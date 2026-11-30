-- Prove2me | solution 1 for VeinottNoDiscount.Improve.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:35.294847+00:00
-- url     : https://prove2.me/submissions/f9eeaedc-d3f7-4640-b400-f13b1ebb8e55

import Mathlib
import Definitions.hex_a2.hex_2c.Def_BlackwellDiscreteDP_NearOne_Model
open Filter Topology BlackwellDiscreteDP.NearOne


/-- **Theorem 2.** For each `0 ≦ β ≦ 1`, there is a β-optimal policy that is stationary and that
is α-optimal for all α, `0 ≦ α ≦ β` (`β ≦ α ≦ 1`), sufficiently near β.

Veinott, On Finding Optimal Policies in Discrete Dynamic Programming with No Discounting,
Ann. Math. Statist. 37(5):1284–1294 (1966), DOI 10.1214/aoms/1177699272, p. 1285, Theorem 2.

**Formalization Note.** "α-optimal" joins the paper's two notions of p. 1285: for `α < 1` it is
β-optimality at discount factor α (`IsBetaOptimal α`, comparison with every policy), and for
`α = 1` it is 1-optimality, the published `IsNearlyOptimal` (Veinott's footnote 2: Blackwell's
"nearly optimal"). The parenthesis is read as a second statement with its own stationary
policy: the first conjunct is the left one-sided neighbourhood `(β − δ, β] ∩ [0, β]`, the second
the right one `[β, β + δ) ∩ [β, 1]`; the case `α = β` lies in both, so each witness is
β-optimal. One `δ > 0` serves the whole neighbourhood and is chosen after the policy. The
model has every action available in every state (`A_s = Act`). -/
theorem solution {St Act : Type*} [Fintype St] [DecidableEq St] [Nonempty St]
    [Fintype Act] [Nonempty Act] (M : Model St Act) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∃ f : St → Act, ∃ δ > (0 : ℝ), ∀ α : ℝ, 0 ≤ α → α ≤ β → β - δ < α →
        (α < 1 → M.IsBetaOptimal α (Policy.stationary f)) ∧
          (α = 1 → M.IsNearlyOptimal (Policy.stationary f))) ∧
      (∃ f : St → Act, ∃ δ > (0 : ℝ), ∀ α : ℝ, β ≤ α → α ≤ 1 → α < β + δ →
        (α < 1 → M.IsBetaOptimal α (Policy.stationary f)) ∧
          (α = 1 → M.IsNearlyOptimal (Policy.stationary f))) := by
            -- stochasticity of Qn
            have hQn : ∀ (π : Policy St Act) (n : ℕ), (∀ s t, 0 ≤ M.Qn π n s t) ∧ ∀ s, ∑ t, M.Qn π n s t = 1 := by
              intro π n
              induction n with
              | zero =>
                refine ⟨fun s t => ?_, fun s => ?_⟩
                · simp only [Model.Qn, Matrix.one_apply]; split_ifs <;> norm_num
                · simp [Model.Qn, Matrix.one_apply]
              | succ n ih =>
                refine ⟨fun s t => ?_, fun s => ?_⟩
                · simp only [Model.Qn, Matrix.mul_apply, Model.Q, Matrix.of_apply]
                  exact Finset.sum_nonneg fun u _ => mul_nonneg (ih.1 s u) (M.q_nonneg _ _ _)
                · simp only [Model.Qn, Matrix.mul_apply, Model.Q, Matrix.of_apply]
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.mul_sum, M.q_sum_one, mul_one]
                  exact ih.2 s
            -- bound
            set R : ℝ := ∑ s, ∑ a, |M.i s a| with hR
            have hiR : ∀ s a, |M.i s a| ≤ R := by
              intro s a
              calc |M.i s a| ≤ ∑ a, |M.i s a| :=
                    Finset.single_le_sum (f := fun a => |M.i s a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
                _ ≤ R := Finset.single_le_sum (f := fun s => ∑ a, |M.i s a|)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
            have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hiR (Classical.arbitrary St) (Classical.arbitrary Act))
            have hterm : ∀ (π : Policy St Act) (n : ℕ) (s : St), |(Matrix.mulVec (M.Qn π n) (M.r (π n))) s| ≤ R := by
              intro π n s
              simp only [Matrix.mulVec, dotProduct]
              calc |∑ t, M.Qn π n s t * M.r (π n) t| ≤ ∑ t, |M.Qn π n s t * M.r (π n) t| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ t, M.Qn π n s t * R := by
                    apply Finset.sum_le_sum; intro t _
                    rw [abs_mul, abs_of_nonneg ((hQn π n).1 s t)]
                    exact mul_le_mul_of_nonneg_left (hiR _ _) ((hQn π n).1 s t)
                _ = R := by rw [← Finset.sum_mul, (hQn π n).2 s, one_mul]
            have hsumm : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (π : Policy St Act) (s : St),
                Summable (fun n : ℕ => α ^ n * (Matrix.mulVec (M.Qn π n) (M.r (π n))) s) := by
              intro α h0 h1 π s
              refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right R) ?_
              intro n
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
              exact mul_le_mul_of_nonneg_left (hterm π n s) (pow_nonneg h0 n)
            have hVapply : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (π : Policy St Act) (s : St),
                M.V α π s = ∑' n : ℕ, α ^ n * (Matrix.mulVec (M.Qn π n) (M.r (π n))) s := by
              intro α h0 h1 π s
              have hs : Summable (fun n : ℕ => α ^ n • (Matrix.mulVec (M.Qn π n) (M.r (π n)))) :=
                Pi.summable.mpr fun s => hsumm α h0 h1 π s
              unfold Model.V
              rw [tsum_apply hs]
              rfl
            have hVbound : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (π : Policy St Act) (s : St),
                |M.V α π s| ≤ (1 - α)⁻¹ * R := by
              intro α h0 h1 π s
              rw [hVapply α h0 h1 π s, ← Real.norm_eq_abs]
              refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one h0 h1).mul_right R) ?_
              intro n
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
              exact mul_le_mul_of_nonneg_left (hterm π n s) (pow_nonneg h0 n)
            have hQshift : ∀ (π : Policy St Act) (n : ℕ),
                M.Qn π (n + 1) = M.Q (π 0) * M.Qn (fun k => π (k + 1)) n := by
              intro π n
              induction n with
              | zero => simp [Model.Qn]
              | succ n ih =>
                rw [Model.Qn, ih, Model.Qn, mul_assoc]
            have hrec : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (π : Policy St Act) (s : St),
                M.V α π s = M.i s (π 0 s) + α * ∑ t, M.q s (π 0 s) t * M.V α (fun k => π (k + 1)) t := by
              intro α h0 h1 π s
              rw [hVapply α h0 h1 π s, (hsumm α h0 h1 π s).tsum_eq_zero_add]
              simp_rw [hVapply α h0 h1 _ _]
              congr 1
              · simp [Model.Qn, Model.r]
              · rw [Finset.mul_sum]
                simp_rw [← tsum_mul_left]
                rw [← Summable.tsum_finsetSum (fun t _ => ((hsumm α h0 h1 _ t).mul_left _).mul_left _)]
                congr 1; ext n
                rw [hQshift, ← Matrix.mulVec_mulVec]
                simp only [Matrix.mulVec, dotProduct, Model.Q, Matrix.of_apply, pow_succ]
                rw [Finset.mul_sum]
                congr 1; ext t; ring
            have hfix : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (f : St → Act) (s : St),
                M.V α (Policy.stationary f) s
                  = M.i s (f s) + α * ∑ t, M.q s (f s) t * M.V α (Policy.stationary f) t :=
              fun α h0 h1 f s => hrec α h0 h1 (Policy.stationary f) s
            have hopt : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (f : St → Act),
                (∀ s a, M.i s a + α * ∑ t, M.q s a t * M.V α (Policy.stationary f) t
                  ≤ M.V α (Policy.stationary f) s) → M.IsBetaOptimal α (Policy.stationary f) := by
              intro α h0 h1 f hB π' s
              set K := (1 - α)⁻¹ * R with hK
              have key : ∀ n : ℕ, ∀ (π : Policy St Act) (s : St),
                  M.V α π s - M.V α (Policy.stationary f) s ≤ α ^ n * (2 * K) := by
                intro n
                induction n with
                | zero =>
                  intro π s
                  have h1' := abs_le.mp (hVbound α h0 h1 π s)
                  have h2' := abs_le.mp (hVbound α h0 h1 (Policy.stationary f) s)
                  simp only [pow_zero, one_mul]
                  linarith
                | succ n ih =>
                  intro π s
                  have hb := hB s (π 0 s)
                  have hsum : ∑ t, M.q s (π 0 s) t * M.V α (fun k => π (k + 1)) t
                      - ∑ t, M.q s (π 0 s) t * M.V α (Policy.stationary f) t ≤ α ^ n * (2 * K) := by
                    rw [← Finset.sum_sub_distrib]
                    calc ∑ t, (M.q s (π 0 s) t * M.V α (fun k => π (k + 1)) t
                          - M.q s (π 0 s) t * M.V α (Policy.stationary f) t)
                        ≤ ∑ t, M.q s (π 0 s) t * (α ^ n * (2 * K)) := by
                          apply Finset.sum_le_sum; intro t _
                          rw [← mul_sub]
                          exact mul_le_mul_of_nonneg_left (ih _ t) (M.q_nonneg _ _ _)
                      _ = α ^ n * (2 * K) := by rw [← Finset.sum_mul, M.q_sum_one, one_mul]
                  rw [hrec α h0 h1 π s, pow_succ]
                  have := mul_le_mul_of_nonneg_left hsum h0
                  nlinarith
              have ht : Tendsto (fun n : ℕ => α ^ n * (2 * K)) atTop (𝓝 0) := by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (2 * K)
              have := ge_of_tendsto' ht (fun n => key n π' s)
              linarith
            have hexist : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∃ f : St → Act,
                ∀ s a, M.i s a + α * ∑ t, M.q s a t * M.V α (Policy.stationary f) t
                  ≤ M.V α (Policy.stationary f) s := by
              intro α h0 h1
              obtain ⟨f, hf⟩ := Finite.exists_max (fun f : St → Act => ∑ s, M.V α (Policy.stationary f) s)
              refine ⟨f, ?_⟩
              by_contra hcon
              push Not at hcon
              obtain ⟨s, a, hsa⟩ := hcon
              set g := Function.update f s a with hg
              set Vf := M.V α (Policy.stationary f) with hVf
              set Vg := M.V α (Policy.stationary g) with hVg
              set c : St → ℝ := fun t => M.i t (g t) + α * ∑ t', M.q t (g t) t' * Vf t' - Vf t with hc
              have hc0 : ∀ t, 0 ≤ c t := by
                intro t
                by_cases hts : t = s
                · subst hts
                  simp only [hc, hg, Function.update_self]
                  linarith
                · simp only [hc, hg, Function.update_of_ne hts]
                  have hft : Vf t = M.i t (f t) + α * ∑ t', M.q t (f t) t' * Vf t' := hfix α h0 h1 f t
                  linarith
              have hcs : 0 < c s := by
                simp only [hc, hg, Function.update_self]
                linarith
              set u : St → ℝ := fun t => Vg t - Vf t with hu
              have hueq : ∀ t, u t = c t + α * ∑ t', M.q t (g t) t' * u t' := by
                intro t
                simp only [hu, hc]
                have hgt : Vg t = M.i t (g t) + α * ∑ x, M.q t (g t) x * Vg x := hfix α h0 h1 g t
                rw [hgt]
                simp only [mul_sub, Finset.sum_sub_distrib]
                ring
              obtain ⟨t0, ht0⟩ := Finite.exists_min u
              have hu0 : 0 ≤ u t0 := by
                have hge : u t0 ≤ ∑ t', M.q t0 (g t0) t' * u t' := by
                  calc u t0 = ∑ t', M.q t0 (g t0) t' * u t0 := by rw [← Finset.sum_mul, M.q_sum_one, one_mul]
                    _ ≤ _ := Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left (ht0 t') (M.q_nonneg _ _ _)
                have := hueq t0
                have := hc0 t0
                have := mul_le_mul_of_nonneg_left hge h0
                nlinarith
              have hpos : ∀ t, 0 ≤ u t := fun t => le_trans hu0 (ht0 t)
              have hus : 0 < u s := by
                rw [hueq s]
                have : 0 ≤ ∑ t', M.q s (g s) t' * u t' :=
                  Finset.sum_nonneg fun t' _ => mul_nonneg (M.q_nonneg _ _ _) (hpos t')
                have := mul_nonneg h0 this
                linarith
              have hlt : ∑ t, Vf t < ∑ t, Vg t :=
                Finset.sum_lt_sum (fun t _ => by linarith [hpos t]) ⟨s, Finset.mem_univ _, by linarith⟩
              have := hf g
              linarith
            -- polynomial machinery
            have hdet_ne : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ f : St → Act, (1 - α • M.Q f).det ≠ 0 := by
              intro α h0 h1 f hdet
              obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
              obtain ⟨s0, hs0⟩ := Finite.exists_max (fun t => |v t|)
              have hvs : ∀ s, v s = α * ∑ t, M.q s (f s) t * v t := by
                intro s
                have h := congrFun hv s
                rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
                have : Matrix.mulVec (M.Q f) v s = ∑ t, M.q s (f s) t * v t := rfl
                rw [this] at h
                linarith
              have hb : |v s0| ≤ α * |v s0| := by
                calc |v s0| = α * |∑ t, M.q s0 (f s0) t * v t| := by
                        rw [hvs s0, abs_mul, abs_of_nonneg h0]
                  _ ≤ α * ∑ t, M.q s0 (f s0) t * |v s0| := by
                        apply mul_le_mul_of_nonneg_left _ h0
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
                        rw [abs_mul, abs_of_nonneg (M.q_nonneg _ _ _)]
                        exact mul_le_mul_of_nonneg_left (hs0 t) (M.q_nonneg _ _ _)
                  _ = α * |v s0| := by rw [← Finset.sum_mul, M.q_sum_one, one_mul]
              have hz : |v s0| = 0 := by
                have := abs_nonneg (v s0)
                nlinarith
              apply hv0
              funext t
              have := hs0 t
              have := abs_nonneg (v t)
              show v t = 0
              exact abs_eq_zero.mp (by linarith)
            let Ap : (St → Act) → Matrix St St (Polynomial ℝ) := fun f =>
              1 - (Polynomial.X : Polynomial ℝ) • (M.Q f).map Polynomial.C
            have hApeval : ∀ (α : ℝ) (f : St → Act),
                (Polynomial.evalRingHom α).mapMatrix (Ap f) = 1 - α • M.Q f := by
              intro α f; ext s t
              simp only [Ap, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
                Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
                Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
              rw [Matrix.one_apply, Matrix.one_apply]
              split_ifs <;> simp
            have hdeteval : ∀ (α : ℝ) (f : St → Act), (Ap f).det.eval α = (1 - α • M.Q f).det := by
              intro α f
              rw [← hApeval, ← RingHom.map_det]; rfl
            have hadjeval : ∀ (α : ℝ) (f : St → Act) (s t : St),
                ((Ap f).adjugate s t).eval α = (1 - α • M.Q f).adjugate s t := by
              intro α f s t
              have := congrFun (congrFun (RingHom.map_adjugate (Polynomial.evalRingHom α) (Ap f)) s) t
              rw [hApeval] at this
              exact this
            let Np : (St → Act) → St → Polynomial ℝ := fun f s =>
              ∑ t, (Ap f).adjugate s t * Polynomial.C (M.i t (f t))
            have hNeval : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (f : St → Act) (s : St),
                (Np f s).eval α = (Ap f).det.eval α * M.V α (Policy.stationary f) s := by
              intro α h0 h1 f s
              set E := 1 - α • M.Q f with hE
              have hEV : Matrix.mulVec E (M.V α (Policy.stationary f)) = M.r f := by
                funext t
                rw [hE, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                have : Matrix.mulVec (M.Q f) (M.V α (Policy.stationary f)) t
                    = ∑ t', M.q t (f t) t' * M.V α (Policy.stationary f) t' := rfl
                rw [this, hfix α h0 h1 f t]
                simp [Model.r]
              have hk : Matrix.mulVec E.adjugate (M.r f) = E.det • M.V α (Policy.stationary f) := by
                rw [← hEV, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
                  Matrix.one_mulVec]
              have hk' := congrFun hk s
              simp only [Pi.smul_apply, smul_eq_mul] at hk'
              rw [hdeteval, ← hk']
              simp only [Np, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hadjeval]
              rfl
            let Bp : (St → Act) → St → Act → Polynomial ℝ := fun f s a =>
              (Ap f).det * Np f s - (Ap f).det ^ 2 * Polynomial.C (M.i s a)
                - Polynomial.X * (Ap f).det * ∑ t, Polynomial.C (M.q s a t) * Np f t
            have hBeval : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (f : St → Act) (s : St) (a : Act),
                (Bp f s a).eval α = ((Ap f).det.eval α) ^ 2 * (M.V α (Policy.stationary f) s
                  - (M.i s a + α * ∑ t, M.q s a t * M.V α (Policy.stationary f) t)) := by
              intro α h0 h1 f s a
              simp only [Bp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, hNeval α h0 h1]
              have hsum : ∑ t, M.q s a t * ((Ap f).det.eval α * M.V α (Policy.stationary f) t)
                  = (Ap f).det.eval α * ∑ t, M.q s a t * M.V α (Policy.stationary f) t := by
                rw [Finset.mul_sum]; congr 1; ext t; ring
              rw [hsum]
              ring
            have hBiff : ∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (f : St → Act) (s : St) (a : Act),
                (0 ≤ (Bp f s a).eval α ↔ M.i s a + α * ∑ t, M.q s a t * M.V α (Policy.stationary f) t
                  ≤ M.V α (Policy.stationary f) s) := by
              intro α h0 h1 f s a
              rw [hBeval α h0 h1]
              have hd : 0 < ((Ap f).det.eval α) ^ 2 := by
                rw [hdeteval]
                exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hdet_ne α h0 h1 f)))
              constructor
              · intro h; have := (mul_nonneg_iff_of_pos_left hd).mp h; linarith
              · intro h; exact mul_nonneg hd.le (by linarith)
            -- sign lemma
            have hsign : ∀ (L : Filter ℝ) (b : ℝ), L ≤ 𝓝 b →
                (∀ k : ℕ, (∀ᶠ x in L, 0 < (x - b) ^ k) ∨ (∀ᶠ x in L, (x - b) ^ k < 0)) →
                ∀ p : Polynomial ℝ, (∀ᶠ x in L, 0 ≤ p.eval x) ∨ (∀ᶠ x in L, p.eval x < 0) := by
              intro L b hLb hpow p
              by_cases hp : p = 0
              · left; simp [hp]
              obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp b
              rw [Polynomial.dvd_iff_isRoot] at hq
              have hqb : q.eval b ≠ 0 := hq
              have hev : ∀ x, p.eval x = (x - b) ^ (p.rootMultiplicity b) * q.eval x := by
                intro x
                conv_lhs => rw [hpq]
                simp
              have hqt : Tendsto (fun x => q.eval x) L (𝓝 (q.eval b)) :=
                (q.continuous.tendsto b).mono_left hLb
              rcases lt_or_gt_of_ne hqb with hneg | hpos
              · have hq' : ∀ᶠ x in L, q.eval x < 0 := hqt.eventually_lt_const hneg
                rcases hpow (p.rootMultiplicity b) with h | h
                · right; filter_upwards [h, hq'] with x hx hqx
                  rw [hev]; exact mul_neg_of_pos_of_neg hx hqx
                · left; filter_upwards [h, hq'] with x hx hqx
                  rw [hev]; exact (mul_pos_of_neg_of_neg hx hqx).le
              · have hq' : ∀ᶠ x in L, 0 < q.eval x := hqt.eventually_const_lt hpos
                rcases hpow (p.rootMultiplicity b) with h | h
                · left; filter_upwards [h, hq'] with x hx hqx
                  rw [hev]; exact (mul_pos hx hqx).le
                · right; filter_upwards [h, hq'] with x hx hqx
                  rw [hev]; exact mul_neg_of_neg_of_pos hx hqx
            have main : ∀ (L : Filter ℝ), L.NeBot → L ≤ 𝓝 β → (∀ᶠ x in L, 0 ≤ x ∧ x < 1) →
                (∀ p : Polynomial ℝ, (∀ᶠ x in L, 0 ≤ p.eval x) ∨ (∀ᶠ x in L, p.eval x < 0)) →
                ∃ f : St → Act, (∀ᶠ x in L, M.IsBetaOptimal x (Policy.stationary f)) ∧
                  (β < 1 → M.IsBetaOptimal β (Policy.stationary f)) := by
              intro L hL hLβ hL01 hsg
              have hall : ∀ᶠ x in L, ∀ y : (St → Act) × St × Act,
                  (0 ≤ (Bp y.1 y.2.1 y.2.2).eval x ↔ ∀ᶠ z in L, 0 ≤ (Bp y.1 y.2.1 y.2.2).eval z) := by
                rw [Filter.eventually_all]
                intro y
                rcases hsg (Bp y.1 y.2.1 y.2.2) with h | h
                · filter_upwards [h] with x hx
                  exact iff_of_true hx h
                · filter_upwards [h] with x hx
                  have hn : ¬ ∀ᶠ z in L, 0 ≤ (Bp y.1 y.2.1 y.2.2).eval z := by
                    intro h'
                    obtain ⟨z, hz1, hz2⟩ := (h.and h').exists
                    exact (not_le.mpr hz1) hz2
                  exact iff_of_false (not_le.mpr hx) hn
              obtain ⟨x0, hx0, hx01⟩ := (hall.and hL01).exists
              obtain ⟨f, hf⟩ := hexist x0 hx01.1 hx01.2
              have hG : ∀ s a, ∀ᶠ z in L, 0 ≤ (Bp f s a).eval z := fun s a =>
                (hx0 (f, s, a)).mp ((hBiff x0 hx01.1 hx01.2 f s a).mpr (hf s a))
              refine ⟨f, ?_, ?_⟩
              · have hG' : ∀ᶠ z in L, ∀ s a, 0 ≤ (Bp f s a).eval z := by
                  rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; exact hG s
                filter_upwards [hG', hL01] with z hz hz01
                exact hopt z hz01.1 hz01.2 f fun s a => (hBiff z hz01.1 hz01.2 f s a).mp (hz s a)
              · intro hβ1'
                apply hopt β hβ0 hβ1' f
                intro s a
                rw [← hBiff β hβ0 hβ1']
                exact ge_of_tendsto (((Bp f s a).continuous.tendsto β).mono_left hLβ) (hG s a)
            -- left conjunct
            have hleft : ∃ f : St → Act, ∃ δ > (0 : ℝ), ∀ α : ℝ, 0 ≤ α → α ≤ β → β - δ < α →
                  (α < 1 → M.IsBetaOptimal α (Policy.stationary f)) ∧
                    (α = 1 → M.IsNearlyOptimal (Policy.stationary f)) := by
              rcases eq_or_lt_of_le hβ0 with hb | hb
              · subst hb
                obtain ⟨f, hf⟩ := hexist 0 le_rfl one_pos
                refine ⟨f, 1, one_pos, fun α ha0 haβ _ => ?_⟩
                have : α = 0 := le_antisymm haβ ha0
                subst this
                exact ⟨fun _ => hopt 0 le_rfl one_pos f hf, fun h => absurd h (by norm_num)⟩
              · have hL01 : ∀ᶠ x in 𝓝[<] β, 0 ≤ x ∧ x < 1 := by
                  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
                  exact ⟨hx.1.le, lt_of_lt_of_le hx.2 hβ1⟩
                have hpowL : ∀ k : ℕ, (∀ᶠ x in 𝓝[<] β, 0 < (x - β) ^ k) ∨ (∀ᶠ x in 𝓝[<] β, (x - β) ^ k < 0) := by
                  intro k
                  rcases Nat.even_or_odd k with hk | hk
                  · left; filter_upwards [self_mem_nhdsWithin] with x hx
                    exact hk.pow_pos (sub_ne_zero.mpr (ne_of_lt hx))
                  · right; filter_upwards [self_mem_nhdsWithin] with x hx
                    exact hk.pow_neg (sub_neg.mpr hx)
                obtain ⟨f, hev, hβopt⟩ := main (𝓝[<] β) inferInstance nhdsWithin_le_nhds hL01
                  (hsign _ β nhdsWithin_le_nhds hpowL)
                obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
                have hl' : l < β := hl
                refine ⟨f, β - l, by linarith, fun α ha0 haβ hlα => ?_⟩
                have hlα' : l < α := by linarith
                rcases eq_or_lt_of_le haβ with he | hlt
                · subst he
                  refine ⟨hβopt, fun h1 => ?_⟩
                  subst h1
                  intro ε hε
                  refine ⟨l, hl', fun b hb1 hb2 π' s => ?_⟩
                  have := hsub ⟨hb1, hb2⟩ π' s
                  linarith
                · exact ⟨fun _ => hsub ⟨hlα', hlt⟩, fun h => absurd h (by linarith)⟩
            refine ⟨hleft, ?_⟩
            rcases eq_or_lt_of_le hβ1 with hb | hb
            · subst hb
              obtain ⟨f, δ, hδ, h⟩ := hleft
              refine ⟨f, 1, one_pos, fun α hα1 hα2 _ => ?_⟩
              have : α = 1 := le_antisymm hα2 hα1
              subst this
              exact h 1 zero_le_one le_rfl (by linarith)
            · have hL01 : ∀ᶠ x in 𝓝[>] β, 0 ≤ x ∧ x < 1 := by
                filter_upwards [Ioo_mem_nhdsGT hb] with x hx
                exact ⟨hβ0.trans hx.1.le, hx.2⟩
              have hpowR : ∀ k : ℕ, (∀ᶠ x in 𝓝[>] β, 0 < (x - β) ^ k) ∨ (∀ᶠ x in 𝓝[>] β, (x - β) ^ k < 0) := by
                intro k; left
                filter_upwards [self_mem_nhdsWithin] with x hx
                exact pow_pos (sub_pos.mpr hx) k
              obtain ⟨f, hev, hβopt⟩ := main (𝓝[>] β) inferInstance nhdsWithin_le_nhds hL01
                (hsign _ β nhdsWithin_le_nhds hpowR)
              obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
              have hu' : β < u := hu
              refine ⟨f, min u 1 - β, by
                have : β < min u 1 := lt_min hu' hb
                linarith, fun α hβα hα1 hαu => ?_⟩
              have hαu' : α < min u 1 := by linarith
              have hαlt1 : α < 1 := lt_of_lt_of_le hαu' (min_le_right _ _)
              refine ⟨fun _ => ?_, fun h => absurd h (ne_of_lt hαlt1)⟩
              rcases eq_or_lt_of_le hβα with he | hlt
              · subst he; exact hβopt hb
              · exact hsub ⟨hlt, lt_of_lt_of_le hαu' (min_le_left _ _)⟩
