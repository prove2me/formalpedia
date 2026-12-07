-- Prove2me | solution 1 for MultiStageAlloc.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:10:56.217593+00:00
-- url     : https://prove2.me/submissions/3a8fa576-b331-4862-99f5-1902540ec4b5

import Mathlib
import Definitions.hex_a8.hex_1f.Def_MultiStageAlloc_Supplement_PrimalMCA
import Definitions.hex_ac.hex_ee.Def_MultiStageAlloc_Supplement_RunMCA

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Theorem 2 (Optimal Multi-Stage Algorithm for Configuration Allocation).** Feng & Niazadeh,
*Batching and Optimal Multi-stage Bipartite Allocations*, arXiv:2211.16581v1, p.26. In the
`K`-stage (fractional) configuration allocation problem, PR-MCA (Algorithm 2) is
`Γ(K)`-competitive, where `Γ(K) = 1 - (1 - 1/K)^K`: for every `K ≥ 1` and every instance (with its
price grid), a run of Algorithm 2 exists, and every run has `Γ(K) · OPT(I) ≤ ALG(I)`, where `OPT` is
the value of PRIMAL-MCA and `ALG` the revenue of the run.

**Formalization Note.** Definition 1's `inf ALG(I)/OPT(I) ≥ α` (p.14) is `0/0` when `OPT(I) = 0`; the
multiplicative form equals it on `OPT(I) > 0` and holds trivially otherwise. Capacities are
`n_j = 1` and prices lie on the grid of §4.1, as in the paper. "Every run" covers every choice of
optimal solution at every stage. -/
theorem solution {U C V : Type*} [Fintype U] [Fintype C] [Fintype V] (K : ℕ) (hK : 1 ≤ K)
    (I : MCAInstance U C V K) :
    (∃ x y z η, IsMCARun I x y z η) ∧
      ∀ x y z η, IsMCARun I x y z η → gammaK K * mcaOPT I ≤ mcaALG I x y η := by
          classical
          -- (A) existence of a run
          have hEX : ∃ x y z η, IsMCARun I x y z η := by
            have hFc : ∀ k, Continuous (regF K k) := by
              intro k
              have hint : ∀ a b : ℝ, IntervalIntegrable (regPoly K k) MeasureTheory.volume a b := by
                intro a b
                by_cases hk : k < K
                · have hc : Continuous (regPoly K k) := by
                    have : regPoly K k = fun x => (1 - (1 - x) / ((K - k : ℕ) : ℝ)) ^ (K - k) := by
                      funext x; simp [regPoly, hk]
                    rw [this]; fun_prop
                  exact hc.intervalIntegrable a b
                · have : regPoly K k = Set.indicator {1} (fun _ => (1:ℝ)) := by
                    funext x; simp [regPoly, hk, Set.indicator]
                  rw [this, intervalIntegrable_iff]
                  exact (MeasureTheory.integrableOn_const (by simp)).indicator (measurableSet_singleton 1)
              exact intervalIntegral.continuous_primitive hint 0
            have hstage : ∀ k (η0 : V → ℕ → ℝ), (∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η0 j τ) →
                ∃ p : (U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ),
                  IsMCAStageOptimal I k η0 p.1 p.2.1 p.2.2 := by
              intro k η0 hη0
              let S : Set ((U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ)) :=
                {p | MCAStageFeasible I k η0 p.1 p.2.1 p.2.2 ∧ ∀ j τ, τ ∉ Finset.Icc 1 I.T → p.2.1 j τ = 0}
              have hScl : IsClosed S := by
                simp only [S, MCAStageFeasible, Set.ofPred_and, Set.ofPred_forall]
                repeat' first
                  | apply IsClosed.inter
                  | apply isClosed_iInter; intro _
                  | exact isClosed_le continuous_const (by fun_prop)
                  | exact isClosed_le (by fun_prop) (by fun_prop)
                  | exact isClosed_eq (by fun_prop) continuous_const
              have hcont : Continuous fun p : (U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ) =>
                  mcaStageObj I k η0 p.1 p.2.1 := by
                have hL : ∀ j τ, Continuous fun p : (U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ) =>
                    levelH I k p.1 p.2.1 j τ := by
                  intro j τ; unfold levelH
                  apply Continuous.add
                  · apply continuous_finsetSum; intro i _; apply continuous_finsetSum; intro c _
                    split_ifs <;> fun_prop
                  · fun_prop
                unfold mcaStageObj
                have := hFc k
                fun_prop
              have hSsub : S ⊆ (Set.univ.pi fun _ : U => Set.univ.pi fun _ : C => Set.univ.pi fun _ : V =>
                  Set.Icc (0:ℝ) 1) ×ˢ (Set.univ.pi fun _ : V => Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) 1) ×ˢ
                  (Set.univ.pi fun _ : U => Set.univ.pi fun _ : C => Set.Icc (0:ℝ) 1) := by
                rintro ⟨x', y', z'⟩ ⟨⟨hx0, hy0, hz0, hxk, hzk, hcap, hzs, hxz, hyη⟩, hyoff⟩
                simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
                have hysum : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, y' j τ ≤ 1 := fun j => by
                  have := hcap j
                  have : 0 ≤ ∑ i ∈ batchSet I k, ∑ c, x' i c j :=
                    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => hx0 i c j
                  linarith
                refine ⟨fun i c j => ⟨hx0 i c j, ?_⟩, fun j τ => ⟨hy0 j τ, ?_⟩, fun i c => ⟨hz0 i c, ?_⟩⟩
                · by_cases hi : I.batch i = k
                  · have h1 : x' i c j ≤ ∑ c', x' i c' j :=
                      Finset.single_le_sum (fun c' _ => hx0 i c' j) (Finset.mem_univ c)
                    have h2 : ∑ c', x' i c' j ≤ ∑ i' ∈ batchSet I k, ∑ c', x' i' c' j :=
                      Finset.single_le_sum (f := fun i' => ∑ c', x' i' c' j)
                        (fun i' _ => Finset.sum_nonneg fun c' _ => hx0 i' c' j) (by simp [batchSet, hi])
                    have h3 := hcap j
                    have h4 : 0 ≤ ∑ τ ∈ Finset.Icc 1 I.T, y' j τ := Finset.sum_nonneg fun τ _ => hy0 j τ
                    linarith
                  · rw [show x' i c j = 0 from hxk i c j hi]; norm_num
                · by_cases hτ : τ ∈ Finset.Icc 1 I.T
                  · exact (Finset.single_le_sum (fun τ _ => hy0 j τ) hτ).trans (hysum j)
                  · rw [show y' j τ = 0 from hyoff j τ hτ]; norm_num
                · by_cases hi : I.batch i = k
                  · exact (Finset.single_le_sum (fun c' _ => hz0 i c') (Finset.mem_univ c)).trans (hzs i hi)
                  · rw [show z' i c = 0 from hzk i c hi]; norm_num
              have hSc : IsCompact S :=
                ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
                  isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
                  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc))).of_isClosed_subset
                  hScl hSsub
              have hne : S.Nonempty := by
                refine ⟨0, ?_, ?_⟩
                · refine ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ _ => rfl,
                    fun _ _ _ => rfl,
                    fun _ => by
                      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
                      exact zero_le_one,
                    fun _ _ => by
                      simp only [Prod.snd_zero, Pi.zero_apply, Finset.sum_const_zero]; exact zero_le_one,
                    fun _ _ _ _ => by simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero]; exact le_rfl,
                    fun j τ hτ => by simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; exact hη0 j τ hτ⟩
                · intro _ _ _; rfl
              obtain ⟨p, hpS, hmax⟩ := hSc.exists_isMaxOn hne hcont.continuousOn
              refine ⟨p, hpS.1, ?_⟩
              intro x' y' z' hf
              obtain ⟨hx0, hy0, hz0, hxk, hzk, hcap, hzs, hxz, hyη⟩ := hf
              let y'' : V → ℕ → ℝ := fun j τ => if τ ∈ Finset.Icc 1 I.T then y' j τ else 0
              have hsumy : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, y'' j τ = ∑ τ ∈ Finset.Icc 1 I.T, y' j τ :=
                fun j => Finset.sum_congr rfl fun τ hτ => by simp only [y'', if_pos hτ]
              have hmem : (x', y'', z') ∈ S := by
                refine ⟨⟨hx0, fun j τ => ?_, hz0, hxk, hzk, fun j => ?_, hzs, hxz, fun j τ hτ => ?_⟩, ?_⟩
                · simp only [y'']; split_ifs
                  · exact hy0 j τ
                  · exact le_rfl
                · simp only; rw [hsumy j]; exact hcap j
                · simp only [y'', if_pos hτ]; exact hyη j τ hτ
                · intro j τ hτ; show y'' j τ = 0; simp only [y'', if_neg hτ]
              have hlev : ∀ j τ, τ ∈ Finset.Icc 1 I.T → levelH I k x' y'' j τ = levelH I k x' y' j τ := by
                intro j τ hτ; unfold levelH; congr 1
                apply Finset.sum_congr rfl; intro τ' hτ'
                simp only [y'']; rw [if_pos]
                simp only [Finset.mem_Icc] at hτ hτ' ⊢; omega
              have hobj : mcaStageObj I k η0 x' y'' = mcaStageObj I k η0 x' y' := by
                have e1 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * (η0 j τ - y'' j τ) =
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * (η0 j τ - y' j τ) :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ hτ => by
                    rw [show y'' j τ = y' j τ from if_pos hτ]
                have e2 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                      (I.wgrid τ - I.wgrid (τ - 1)) * regF K k (levelH I k x' y'' j τ) =
                    ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                      (I.wgrid τ - I.wgrid (τ - 1)) * regF K k (levelH I k x' y' j τ) :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ hτ => by
                    rw [hlev j τ hτ]
                unfold mcaStageObj
                rw [e1, e2]
              have h1 : mcaStageObj I k η0 x' y'' ≤ mcaStageObj I k η0 p.1 p.2.1 :=
                isMaxOn_iff.mp hmax (x', y'', z') hmem
              linarith [h1, hobj]
            let opt : ℕ → (V → ℕ → ℝ) → (U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ) := fun k η0 =>
              if h : ∃ p : (U → C → V → ℝ) × (V → ℕ → ℝ) × (U → C → ℝ),
                IsMCAStageOptimal I k η0 p.1 p.2.1 p.2.2 then Classical.choose h else 0
            let η : ℕ → V → ℕ → ℝ := fun n => Nat.rec (motive := fun _ => V → ℕ → ℝ) 0
              (fun m ηm => etaNext I (m+1) (opt (m+1) ηm).1 (opt (m+1) ηm).2.1) n
            have hη_succ : ∀ m, η (m+1) = etaNext I (m+1) (opt (m+1) (η m)).1 (opt (m+1) (η m)).2.1 :=
              fun m => rfl
            have hspec : ∀ m (η0 : V → ℕ → ℝ), (∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η0 j τ) →
                IsMCAStageOptimal I m η0 (opt m η0).1 (opt m η0).2.1 (opt m η0).2.2 := by
              intro m η0 h0
              have hex := hstage m η0 h0
              simp only [opt, dif_pos hex]
              exact Classical.choose_spec hex
            have hη_nn : ∀ m j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η m j τ := by
              intro m
              induction m with
              | zero => intro j τ _; simp [η]
              | succ m ih =>
                intro j τ _
                rw [hη_succ]
                obtain ⟨hx0, hy0, -⟩ := (hspec (m+1) (η m) ih).1
                unfold etaNext
                apply add_nonneg _ (hy0 j τ)
                apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
                split_ifs
                · exact hx0 i c j
                · exact le_rfl
            refine ⟨fun k => (opt k (η (k-1))).1, fun k => (opt k (η (k-1))).2.1,
              fun k => (opt k (η (k-1))).2.2, η, ?_, ?_⟩
            · intro j τ _; simp [η]
            · intro k hk1 _
              obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
              simp only [Nat.add_sub_cancel]
              exact ⟨hspec (m+1) (η m) (hη_nn m), fun j τ _ => by rw [hη_succ]⟩
          -- (B) facts on regPoly
          have hP0 : ∀ k, k ≤ K → ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 ≤ regPoly K k h ∧ regPoly K k h ≤ 1 := by
            intro k hk h h0 h1
            unfold regPoly
            split_ifs with hkK hh
            · have hm : (1 : ℝ) ≤ ((K - k : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
              have hd0 : 0 ≤ (1 - h) / ((K - k : ℕ) : ℝ) :=
                div_nonneg (sub_nonneg.2 h1) (zero_le_one.trans hm)
              have hd1 : (1 - h) / ((K - k : ℕ) : ℝ) ≤ 1 - h := div_le_self (sub_nonneg.2 h1) hm
              have hb0 : 0 ≤ 1 - (1 - h) / ((K - k : ℕ) : ℝ) :=
                sub_nonneg.2 (hd1.trans (sub_le_self 1 h0))
              exact ⟨pow_nonneg hb0 _, pow_le_one₀ hb0 (sub_le_self 1 hd0)⟩
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨le_rfl, zero_le_one⟩
          have hP1 : ∀ k, k ≤ K → ∀ h : ℝ, 0 ≤ h → h ≤ 1 → (regPoly K k h < 1 ↔ h < 1) := by
            intro k hk h h0 h1
            unfold regPoly
            split_ifs with hkK hh
            · have hm : (1 : ℝ) ≤ ((K - k : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
              have hd1 : (1 - h) / ((K - k : ℕ) : ℝ) ≤ 1 - h := div_le_self (sub_nonneg.2 h1) hm
              have hb0 : 0 ≤ 1 - (1 - h) / ((K - k : ℕ) : ℝ) :=
                sub_nonneg.2 (hd1.trans (sub_le_self 1 h0))
              rw [pow_lt_one_iff_of_nonneg hb0 (by omega), sub_lt_self_iff,
                div_pos_iff_of_pos_right (zero_lt_one.trans_le hm), sub_pos]
            · subst hh; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
            · exact ⟨fun _ => lt_of_le_of_ne h1 hh, fun _ => one_pos⟩
          have hSEQ : ∀ h : ℕ → ℝ, h 0 = 0 → (∀ k, k ≤ K → 0 ≤ h k ∧ h k ≤ 1) →
              (∀ k, k < K → h k ≤ h (k + 1)) → ∀ k, k ≤ K →
              gammaK K - 1 + regPoly K k (h k) ≤
                ∑ k' ∈ Finset.Icc 1 k, (h k' - h (k' - 1)) * regPoly K k' (h k') := by
            have hstep : ∀ k, k + 1 ≤ K → ∀ h h' : ℝ, 0 ≤ h' → h' ≤ h → h ≤ 1 →
                regPoly K (k + 1) h - regPoly K k h' ≤ (h - h') * regPoly K (k + 1) h := by
              intro k hk h h' h0 hle h1
              rcases Nat.lt_or_ge (k + 1) K with hlt | hge
              · have hkK : k < K := by omega
                unfold regPoly
                rw [if_pos hlt, if_pos hkK]
                obtain ⟨m, hm1, hmdef⟩ : ∃ m, 1 ≤ m ∧ K - (k + 1) = m := ⟨_, by omega, rfl⟩
                have hKk : K - k = m + 1 := by omega
                rw [hmdef, hKk]
                push_cast
                have hm : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm1
                have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm
                have hm1' : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left hm0.le
                have hm0' : (0 : ℝ) < (m : ℝ) + 1 := zero_lt_one.trans_le hm1'
                obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - (1 - h) / (m : ℝ) := ⟨_, rfl⟩
                obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 - (1 - h') / ((m : ℝ) + 1) := ⟨_, rfl⟩
                rw [← hu, ← hv]
                have h1h : (m : ℝ) * (1 - u) = 1 - h := by
                  rw [hu, sub_sub_cancel, mul_div_cancel₀ _ hm0.ne']
                have hh' : ((m : ℝ) + 1) * (1 - v) = 1 - h' := by
                  rw [hv, sub_sub_cancel, mul_div_cancel₀ _ hm0'.ne']
                have hu0 : 0 ≤ u := by
                  rw [hu]
                  exact sub_nonneg.2 ((div_le_self (sub_nonneg.2 h1) hm).trans
                    (sub_le_self 1 (h0.trans hle)))
                have hv0 : 0 ≤ v := by
                  rw [hv]
                  exact sub_nonneg.2 ((div_le_self (sub_nonneg.2 (hle.trans h1)) hm1').trans
                    (sub_le_self 1 h0))
                -- tangent line inequality
                have htan : u ^ (m + 1) + ((m : ℝ) + 1) * u ^ m * (v - u) ≤ v ^ (m + 1) := by
                  rcases eq_or_lt_of_le hu0 with hu00 | hupos
                  · rw [← hu00, zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m ≠ 0), mul_zero,
                      zero_mul, add_zero]
                    exact pow_nonneg hv0 _
                  · have hb := one_add_mul_le_pow (a := v / u - 1)
                      (le_trans (by norm_num) (sub_le_sub_right (div_nonneg hv0 hu0) 1)) (m + 1)
                    rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos hupos _)] at hb
                    have e2 : (v / u - 1) * u = v - u := by
                      rw [sub_mul, div_mul_cancel₀ v hupos.ne', one_mul]
                    have e3 : u ^ (m + 1) + ((m : ℝ) + 1) * u ^ m * (v - u)
                        = (1 + ((m + 1 : ℕ) : ℝ) * (v / u - 1)) * u ^ (m + 1) := by
                      push_cast
                      linear_combination (-((m : ℝ) + 1) * u ^ m) * e2
                    rw [e3]; exact hb
                have key : u ^ m * (1 - h + h') ≤ v ^ (m + 1) := by
                  have e : u ^ m * (1 - h + h') = u ^ (m + 1) + ((m : ℝ) + 1) * u ^ m * (v - u) := by
                    linear_combination u ^ m * hh' - u ^ m * h1h
                  rw [e]; exact htan
                linear_combination key
              · have hkK : k + 1 = K := by omega
                have hk : k < K := by omega
                have hm1 : K - k = 1 := by omega
                unfold regPoly
                rw [if_neg (by omega), if_pos hk, hm1]
                simp only [Nat.cast_one, div_one, pow_one, sub_sub_cancel]
                split_ifs with hh
                · subst hh; linarith only [h0]
                · linarith only [h0]
            intro h h00 hb hmono k
            induction k with
            | zero =>
              intro _
              have hK0 : 0 < K := by omega
              simp only [Finset.Icc_eq_empty_of_lt, zero_lt_one,
                Finset.sum_empty]
              rw [h00]
              unfold regPoly gammaK
              rw [if_pos hK0]
              simp
            | succ k ih =>
              intro hk
              have ih' := ih (by omega)
              rw [Finset.sum_Icc_succ_top (by omega)]
              have hs := hstep k hk (h (k + 1)) (h k) (hb k (by omega)).1 (hmono k (by omega))
                (hb (k + 1) hk).2
              simp only [Nat.add_sub_cancel]
              linarith only [ih', hs]
        -- Blocks for hAbel, hObj (new helper), hLINK, hLIN; paste in place of the (C)-(D) section of Skeleton.lean
          -- (C) Abel identity: revenue of a stage in terms of levels
          have hAbel : ∀ k (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ) (j : V),
              (∑ i ∈ batchSet I k, ∑ c, I.price i c j * x' i c j) +
                ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * y' j τ =
              ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * levelH I k x' y' j σ := by
            intro k x' y' j
            have hmono : ∀ a b, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
              intro a b hab hbT
              induction b with
              | zero => omega
              | succ n ih =>
                have h1 := I.wgrid_lt n (by omega)
                rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
                · exact lt_trans (ih h (by omega)) h1
                · subst h; exact h1
            have htel : ∀ ℓ, ∑ σ ∈ Finset.Icc 1 ℓ, (I.wgrid σ - I.wgrid (σ - 1)) = I.wgrid ℓ := by
              intro ℓ
              induction ℓ with
              | zero => simp [I.wgrid_zero]
              | succ n ih =>
                rw [Finset.sum_Icc_succ_top (by omega), ih]
                simp
            have hprice : ∀ i c, ∑ σ ∈ Finset.Icc 1 I.T,
                (if I.wgrid σ ≤ I.price i c j then (I.wgrid σ - I.wgrid (σ - 1)) else 0) = I.price i c j := by
              intro i c
              obtain ⟨ℓ, hℓ, hp⟩ := I.price_mem i c j
              rw [← Finset.sum_filter]
              have : (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ I.price i c j) = Finset.Icc 1 ℓ := by
                ext σ
                simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
                rw [hp]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  refine ⟨h1, ?_⟩
                  by_contra hc
                  exact absurd h3 (not_le.mpr (hmono ℓ σ (by omega) h2))
                · rintro ⟨h1, h2⟩
                  refine ⟨⟨h1, by omega⟩, ?_⟩
                  rcases Nat.lt_or_eq_of_le h2 with h | h
                  · exact (hmono σ ℓ h hℓ.2).le
                  · rw [h]
              rw [this, htel, hp]
            have hy : ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * ∑ τ' ∈ Finset.Icc σ I.T, y' j τ'
                = ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * y' j τ := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm' (s := Finset.Icc 1 I.T) (t := fun σ => Finset.Icc σ I.T)
                (t' := Finset.Icc 1 I.T) (s' := fun τ => Finset.Icc 1 τ)
                (f := fun σ τ => (I.wgrid σ - I.wgrid (σ - 1)) * y' j τ)
                (by intro σ τ; simp only [Finset.mem_Icc]; omega)]
              refine Finset.sum_congr rfl (fun τ _ => ?_)
              rw [← Finset.sum_mul, htel]
            simp only [levelH, mul_add, Finset.sum_add_distrib, hy]
            congr 1
            have e1 : ∀ σ, (I.wgrid σ - I.wgrid (σ - 1)) * ∑ i ∈ batchSet I k, ∑ c,
                (if I.wgrid σ ≤ I.price i c j then x' i c j else 0) = ∑ i ∈ batchSet I k, ∑ c,
                (if I.wgrid σ ≤ I.price i c j then (I.wgrid σ - I.wgrid (σ - 1)) else 0) * x' i c j := by
              intro σ
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              split_ifs <;> ring
            simp only [e1]
            symm
            calc ∑ σ ∈ Finset.Icc 1 I.T, ∑ i ∈ batchSet I k, ∑ c,
                (if I.wgrid σ ≤ I.price i c j then (I.wgrid σ - I.wgrid (σ - 1)) else 0) * x' i c j
                = ∑ i ∈ batchSet I k, ∑ σ ∈ Finset.Icc 1 I.T, ∑ c,
                (if I.wgrid σ ≤ I.price i c j then (I.wgrid σ - I.wgrid (σ - 1)) else 0) * x' i c j :=
                  Finset.sum_comm
              _ = ∑ i ∈ batchSet I k, ∑ c, ∑ σ ∈ Finset.Icc 1 I.T,
                (if I.wgrid σ ≤ I.price i c j then (I.wgrid σ - I.wgrid (σ - 1)) else 0) * x' i c j :=
                  Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
              _ = _ := by
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => ?_))
                  rw [← Finset.sum_mul, hprice i c]
          -- objective identity
          have hObj : ∀ k (η0 : V → ℕ → ℝ) (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ),
              mcaStageObj I k η0 x' y' =
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * levelH I k x' y' j σ
                - ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * η0 j τ
                - ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                    regF K k (levelH I k x' y' j σ) := by
            intro k η0 x' y'
            simp only [mcaStageObj, ← hAbel]
            have e1 : ∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x' i c j =
                ∑ j, ∑ i ∈ batchSet I k, ∑ c, I.price i c j * x' i c j := by
              calc ∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x' i c j
                  = ∑ i ∈ batchSet I k, ∑ j, ∑ c, I.price i c j * x' i c j :=
                    Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
                _ = _ := Finset.sum_comm
            rw [e1, Finset.sum_add_distrib]
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          -- (D) linearized optimality
          have hLIN : ∀ k, 1 ≤ k → k < K → ∀ (η0 : V → ℕ → ℝ) xk yk zk,
              IsMCAStageOptimal I k η0 xk yk zk →
              ∀ x' y' z', MCAStageFeasible I k η0 x' y' z' →
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (1 - regPoly K k (levelH I k xk yk j σ)) * levelH I k x' y' j σ ≤
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (1 - regPoly K k (levelH I k xk yk j σ)) * levelH I k xk yk j σ := by
            intro k hk1 hkK η0 xk yk zk hopt x' y' z' hf'
            have hf := hopt.1
            -- grid
            have hΔ : ∀ σ ∈ Finset.Icc 1 I.T, 0 ≤ I.wgrid σ - I.wgrid (σ - 1) := by
              intro σ hσ
              have h := Finset.mem_Icc.1 hσ
              have := I.wgrid_lt (σ - 1) (by omega)
              rw [Nat.sub_add_cancel h.1] at this
              exact sub_nonneg.2 this.le
            -- polynomial form
            have hm : (1:ℝ) ≤ ((K - k : ℕ) : ℝ) := by
              have : 1 ≤ K - k := by omega
              exact_mod_cast this
            have hpoly : ∀ s, regPoly K k s = (1 - (1 - s) / ((K - k : ℕ) : ℝ)) ^ (K - k) := by
              intro s; unfold regPoly; rw [if_pos hkK]
            have hcont : Continuous (regPoly K k) := by
              have : regPoly K k = fun s => (1 - (1 - s) / ((K - k : ℕ) : ℝ)) ^ (K - k) := funext hpoly
              rw [this]; fun_prop
            have hpos : (0:ℝ) < ((K - k : ℕ) : ℝ) := lt_of_lt_of_le one_pos hm
            have hbase : ∀ s, 0 ≤ s → 0 ≤ 1 - (1 - s) / ((K - k : ℕ) : ℝ) := fun s hs =>
              sub_nonneg.2 ((div_le_one hpos).2 (le_trans (sub_le_self 1 hs) hm))
            have hmono : ∀ a b, 0 ≤ a → a ≤ b → regPoly K k a ≤ regPoly K k b := by
              intro a b ha hab
              rw [hpoly, hpoly]
              exact pow_le_pow_left₀ (hbase a ha)
                (sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left hab 1) hpos.le) 1) _
            have hFd : ∀ a b, 0 ≤ a → 0 ≤ b → regF K k b - regF K k a ≤ (b - a) * regPoly K k b := by
              intro a b ha hb
              have hi : ∀ u v : ℝ, IntervalIntegrable (regPoly K k) MeasureTheory.volume u v :=
                fun u v => hcont.intervalIntegrable u v
              unfold regF
              rw [intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]
              rcases le_total a b with hab | hab
              · have := intervalIntegral.integral_mono_on hab (hi a b)
                  (intervalIntegrable_const (c := regPoly K k b))
                  (fun s hs => hmono s b (le_trans ha hs.1) hs.2)
                rw [intervalIntegral.integral_const, smul_eq_mul] at this
                exact this
              · have := intervalIntegral.integral_mono_on hab
                  (intervalIntegrable_const (c := regPoly K k b)) (hi b a)
                  (fun s hs => hmono b s hb hs.1)
                rw [intervalIntegral.integral_const, smul_eq_mul] at this
                rw [intervalIntegral.integral_symm]
                linarith
            -- feasibility bounds of levelH
            have hHb : ∀ (xa : U → C → V → ℝ) ya za, MCAStageFeasible I k η0 xa ya za →
                ∀ j σ, σ ∈ Finset.Icc 1 I.T → 0 ≤ levelH I k xa ya j σ ∧ levelH I k xa ya j σ ≤ 1 := by
              intro xa ya za hfa j σ hσ
              obtain ⟨hx0, hy0, -, -, -, hcap, -⟩ := hfa
              simp only [Finset.mem_Icc] at hσ
              constructor
              · unfold levelH
                apply add_nonneg
                · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
                  split_ifs
                  · exact hx0 i c j
                  · exact le_refl 0
                · exact Finset.sum_nonneg (fun τ _ => hy0 j τ)
              · refine le_trans ?_ (hcap j)
                unfold levelH
                apply add_le_add
                · apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
                  split_ifs
                  · exact le_refl _
                  · exact hx0 i c j
                · apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro τ hτ; simp only [Finset.mem_Icc] at hτ ⊢; omega
                  · intro τ _ _; exact hy0 j τ
            -- convex combination
            let xt : ℝ → U → C → V → ℝ := fun t i c j => xk i c j + t * (x' i c j - xk i c j)
            let yt : ℝ → V → ℕ → ℝ := fun t j τ => yk j τ + t * (y' j τ - yk j τ)
            let zt : ℝ → U → C → ℝ := fun t i c => zk i c + t * (z' i c - zk i c)
            have hite : ∀ (p : Prop) [Decidable p] (t a b : ℝ),
                (if p then a + t * (b - a) else 0) =
                  (if p then a else 0) + t * ((if p then b else 0) - (if p then a else 0)) := by
              intro p _ t a b; split_ifs <;> ring
            have hHt : ∀ t j σ, levelH I k (xt t) (yt t) j σ =
                levelH I k xk yk j σ + t * (levelH I k x' y' j σ - levelH I k xk yk j σ) := by
              intro t j σ
              simp only [levelH, xt, yt, hite, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_sub_distrib]
              ring
            have hfeas : ∀ t, 0 ≤ t → t ≤ 1 → MCAStageFeasible I k η0 (xt t) (yt t) (zt t) := by
              intro t ht0 ht1
              obtain ⟨hx0, hy0, hz0, hxk, hzk, hcap, hzs, hxz, hyη⟩ := hf
              obtain ⟨hx0', hy0', hz0', hxk', hzk', hcap', hzs', hxz', hyη'⟩ := hf'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i c j; simp only [xt]
                have := mul_nonneg (sub_nonneg.2 ht1) (hx0 i c j); have := mul_nonneg ht0 (hx0' i c j); linarith
              · intro j τ; simp only [yt]
                have := mul_nonneg (sub_nonneg.2 ht1) (hy0 j τ); have := mul_nonneg ht0 (hy0' j τ); linarith
              · intro i c; simp only [zt]
                have := mul_nonneg (sub_nonneg.2 ht1) (hz0 i c); have := mul_nonneg ht0 (hz0' i c); linarith
              · intro i c j hb; simp only [xt, hxk i c j hb, hxk' i c j hb]; ring
              · intro i c hb; simp only [zt, hzk i c hb, hzk' i c hb]; ring
              · intro j
                have h1 := hcap j; have h2 := hcap' j
                simp only [xt, yt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
                have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1); have := mul_le_mul_of_nonneg_left h2 ht0
                linarith
              · intro i hb
                have h1 := hzs i hb; have h2 := hzs' i hb
                simp only [zt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
                have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1); have := mul_le_mul_of_nonneg_left h2 ht0
                linarith
              · intro i c j hb
                have h1 := hxz i c j hb; have h2 := hxz' i c j hb
                simp only [xt, zt]
                have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1); have := mul_le_mul_of_nonneg_left h2 ht0
                linarith
              · intro j τ hτ
                have h1 := hyη j τ hτ; have h2 := hyη' j τ hτ
                simp only [yt]
                have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1); have := mul_le_mul_of_nonneg_left h2 ht0
                linarith
            -- the function G
            let H : V → ℕ → ℝ := fun j σ => levelH I k xk yk j σ
            let δ : V → ℕ → ℝ := fun j σ => levelH I k x' y' j σ - levelH I k xk yk j σ
            let G : ℝ → ℝ := fun t => ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
              δ j σ * (1 - regPoly K k (H j σ + t * δ j σ))
            have hGcont : Continuous G :=
              continuous_finset_sum _ (fun j _ => continuous_finset_sum _ (fun σ _ =>
                continuous_const.mul (continuous_const.sub (hcont.comp
                  (continuous_const.add (continuous_id.mul continuous_const))))))
            have hGneg : ∀ t, 0 < t → t < 1 → G t ≤ 0 := by
              intro t ht0 ht1
              have key : t * G t ≤ mcaStageObj I k η0 (xt t) (yt t) - mcaStageObj I k η0 xk yk := by
                rw [hObj, hObj]
                simp only [hHt, G, Finset.mul_sum]
                have : ∀ j, ∀ σ ∈ Finset.Icc 1 I.T,
                    t * ((I.wgrid σ - I.wgrid (σ - 1)) * δ j σ * (1 - regPoly K k (H j σ + t * δ j σ)))
                    ≤ (I.wgrid σ - I.wgrid (σ - 1)) * (H j σ + t * δ j σ) -
                        (I.wgrid σ - I.wgrid (σ - 1)) * regF K k (H j σ + t * δ j σ) -
                      ((I.wgrid σ - I.wgrid (σ - 1)) * H j σ -
                        (I.wgrid σ - I.wgrid (σ - 1)) * regF K k (H j σ)) := by
                  intro j σ hσ
                  have hb1 := hHb _ _ _ hf j σ hσ
                  have hb2 := hHb _ _ _ (hfeas t ht0.le ht1.le) j σ hσ
                  rw [hHt] at hb2
                  have hd := hFd (H j σ) (H j σ + t * δ j σ) hb1.1 hb2.1
                  have hD := hΔ σ hσ
                  have := mul_le_mul_of_nonneg_left hd hD
                  simp only [H, δ] at this ⊢
                  linarith
                have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Finset.sum_le_sum (this j))
                simp only [Finset.sum_sub_distrib] at hs ⊢
                simp only [H, δ] at hs
                linarith
              have h2 : t * G t ≤ 0 := by
                have := hopt.2 (xt t) (yt t) (zt t) (hfeas t ht0.le ht1.le)
                linarith
              by_contra hc
              push Not at hc
              have := mul_pos ht0 hc
              linarith
            have hG0 : G 0 ≤ 0 := by
              have ht : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) :=
                (hGcont.tendsto 0).mono_left nhdsWithin_le_nhds
              apply le_of_tendsto ht
              filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
              exact hGneg t ht.1 ht.2
            simp only [G, zero_mul, add_zero, H, δ] at hG0
            have : ∀ j, ∀ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (1 - regPoly K k (levelH I k xk yk j σ)) * levelH I k x' y' j σ =
                (I.wgrid σ - I.wgrid (σ - 1)) *
                  (levelH I k x' y' j σ - levelH I k xk yk j σ) *
                    (1 - regPoly K k (levelH I k xk yk j σ)) +
                (I.wgrid σ - I.wgrid (σ - 1)) *
                  (1 - regPoly K k (levelH I k xk yk j σ)) * levelH I k xk yk j σ := by
              intro j σ _; ring
            rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (this j))]
            simp only [Finset.sum_add_distrib]
            linarith
          have hLINK : ∀ (η0 : V → ℕ → ℝ) xk yk zk,
              IsMCAStageOptimal I K η0 xk yk zk →
              ∀ x' y' z', MCAStageFeasible I K η0 x' y' z' →
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * 1 * levelH I K x' y' j σ ≤
              ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * 1 * levelH I K xk yk j σ := by
            intro η0 xk yk zk hopt x' y' z' hf
            have hF0 : ∀ t, regF K K t = 0 := by
              intro t
              unfold regF
              apply intervalIntegral.integral_zero_ae
              have : ({(1:ℝ)}ᶜ : Set ℝ) ∈ MeasureTheory.ae MeasureTheory.volume :=
                MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 1)
              filter_upwards [this] with s hs _
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
              simp [regPoly, hs]
            have h := hopt.2 x' y' z' hf
            rw [hObj, hObj] at h
            simp only [hF0, mul_zero, Finset.sum_const_zero, sub_zero, mul_one] at h ⊢
            linarith
          -- (E) exchange lemmas
          have hF2 : ∀ k (η0 W : V → ℕ → ℝ) xk yk zk,
              (∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η0 j τ) → MCAStageFeasible I k η0 xk yk zk →
              (∀ j σ, 0 ≤ W j σ) →
              (∀ x' y' z', MCAStageFeasible I k η0 x' y' z' →
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k x' y' j σ ≤
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k xk yk j σ) →
              ∀ j τ, τ ∈ Finset.Icc 1 I.T → levelH I k xk yk j τ < 1 → 0 < W j τ →
                ∀ τ' ∈ Finset.Icc τ I.T, yk j τ' = η0 j τ' := by
            classical
            intro k η0 W xk yk zk hη0 hfeas hW hopt j τ hτ hH hWτ τ' hτ'
            obtain ⟨hx0, hy0, hz0, hxb, hzb, hcap, hzs, hxξ, hyη⟩ := hfeas
            have hτ1 : 1 ≤ τ := (Finset.mem_Icc.1 hτ).1
            have hτT : τ ≤ I.T := (Finset.mem_Icc.1 hτ).2
            have hτ'1 : τ ≤ τ' := (Finset.mem_Icc.1 hτ').1
            have hτ'T : τ' ≤ I.T := (Finset.mem_Icc.1 hτ').2
            have hτ'L : τ' ∈ Finset.Icc 1 I.T := Finset.mem_Icc.2 ⟨by omega, hτ'T⟩
            by_contra hne
            have hlt : yk j τ' < η0 j τ' := lt_of_le_of_ne (hyη j τ' hτ'L) hne
            have hmono : ∀ a b, a ≤ b → b ≤ I.T → I.wgrid a ≤ I.wgrid b := by
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => intro _; exact le_rfl
              | succ n hn ih => intro hn1; exact (ih (by omega)).trans (I.wgrid_lt n (by omega)).le
            have hΔ : ∀ σ ∈ Finset.Icc 1 I.T, 0 < I.wgrid σ - I.wgrid (σ - 1) := by
              intro σ hσ
              have h1 := Finset.mem_Icc.1 hσ
              have := I.wgrid_lt (σ - 1) (by omega)
              rw [show σ - 1 + 1 = σ by omega] at this
              linarith
            have hp1 : ∀ i c j', I.wgrid 1 ≤ I.price i c j' := by
              intro i c j'
              obtain ⟨t, ht, hpt⟩ := I.price_mem i c j'
              have ht' := Finset.mem_Icc.1 ht
              rw [hpt]; exact hmono 1 t ht'.1 ht'.2
            have hcapH : ∀ (x'' : U → C → V → ℝ) (y'' : V → ℕ → ℝ) j',
                (∑ i ∈ batchSet I k, ∑ c, x'' i c j') + ∑ τ'' ∈ Finset.Icc 1 I.T, y'' j' τ'' =
                  levelH I k x'' y'' j' 1 := by
              intro x'' y'' j'
              unfold levelH
              congr 1
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro c _
              rw [if_pos (hp1 i c j')]
            have hHle : ∀ σ, 1 ≤ σ → levelH I k xk yk j σ ≤ 1 := by
              intro σ hσ
              have h1 : levelH I k xk yk j σ ≤ levelH I k xk yk j 1 := by
                unfold levelH
                apply add_le_add
                · apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
                  rw [if_pos (hp1 i c j)]
                  split_ifs
                  · exact le_rfl
                  · exact hx0 i c j
                · apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
                  · intro t _ _; exact hy0 j t
              rw [← hcapH] at h1; exact h1.trans (hcap j)
            have hdec : ∀ (x'' : U → C → V → ℝ) (y'' : V → ℕ → ℝ) σ, 1 ≤ σ → σ ≤ τ →
                levelH I k x'' y'' j σ = levelH I k x'' y'' j τ +
                  (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j ∧ ¬ I.wgrid τ ≤ I.price i c j
                    then x'' i c j else 0) +
                  ∑ σ'' ∈ Finset.Ico σ τ, y'' j σ'' := by
              intro x'' y'' σ h1 h2
              have hw : I.wgrid σ ≤ I.wgrid τ := hmono σ τ h2 hτT
              unfold levelH
              have hx : (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j then x'' i c j else 0) =
                  (∑ i ∈ batchSet I k, ∑ c, if I.wgrid τ ≤ I.price i c j then x'' i c j else 0) +
                  (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j ∧ ¬ I.wgrid τ ≤ I.price i c j
                    then x'' i c j else 0) := by
                rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro c _
                by_cases h3 : I.wgrid τ ≤ I.price i c j
                · have h4 : I.wgrid σ ≤ I.price i c j := hw.trans h3
                  simp [h3, h4]
                · by_cases h4 : I.wgrid σ ≤ I.price i c j <;> simp [h3, h4]
              have hy : ∑ σ'' ∈ Finset.Icc σ I.T, y'' j σ'' =
                  ∑ σ'' ∈ Finset.Ico σ τ, y'' j σ'' + ∑ σ'' ∈ Finset.Icc τ I.T, y'' j σ'' := by
                have e1 : Finset.Icc σ I.T = Finset.Ico σ (I.T + 1) := by ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                have e2 : Finset.Icc τ I.T = Finset.Ico τ (I.T + 1) := by ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                rw [e1, e2, Finset.sum_Ico_consecutive _ h2 (by omega)]
              rw [hx, hy]; ring
            obtain ⟨a, ha⟩ : ∃ a, a = min (η0 j τ' - yk j τ') (1 - levelH I k xk yk j τ) := ⟨_, rfl⟩
            have h1H : 0 < 1 - levelH I k xk yk j τ := sub_pos.2 hH
            have hapos : 0 < a := by rw [ha]; exact lt_min (sub_pos.2 hlt) h1H
            have hag : a ≤ η0 j τ' - yk j τ' := by rw [ha]; exact min_le_left _ _
            have ha1 : a ≤ 1 - levelH I k xk yk j τ := by rw [ha]; exact min_le_right _ _
            obtain ⟨s, hs⟩ : ∃ s, s = a / (1 - levelH I k xk yk j τ) := ⟨_, rfl⟩
            have hspos : 0 < s := by rw [hs]; exact div_pos hapos h1H
            have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one h1H).2 ha1
            have hsa : s * (1 - levelH I k xk yk j τ) = a := by rw [hs]; exact div_mul_cancel₀ a h1H.ne'
            obtain ⟨x', hx'⟩ : ∃ x' : U → C → V → ℝ, x' = fun i c j' =>
                if j' = j ∧ ¬ I.wgrid τ ≤ I.price i c j' then (1 - s) * xk i c j' else xk i c j' :=
              ⟨_, rfl⟩
            obtain ⟨y', hy'⟩ : ∃ y' : V → ℕ → ℝ, y' = fun j' σ =>
                if j' = j then (if σ < τ then (1 - s) * yk j' σ else if σ = τ' then yk j' σ + a
                  else yk j' σ) else yk j' σ := ⟨_, rfl⟩
            have hup : ∀ σ, τ ≤ σ → σ ≤ I.T → levelH I k x' y' j σ =
                levelH I k xk yk j σ + (if τ' ∈ Finset.Icc σ I.T then a else 0) := by
              intro σ h1 h2
              have hw : I.wgrid τ ≤ I.wgrid σ := hmono τ σ h1 h2
              unfold levelH
              have hx : (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j then x' i c j else 0) =
                  (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j then xk i c j else 0) := by
                apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro c _
                by_cases h3 : I.wgrid σ ≤ I.price i c j
                · have h4 : I.wgrid τ ≤ I.price i c j := hw.trans h3
                  simp [hx', h3, h4]
                · simp [h3]
              have hy : ∑ σ'' ∈ Finset.Icc σ I.T, y' j σ'' =
                  ∑ σ'' ∈ Finset.Icc σ I.T, (yk j σ'' + if σ'' = τ' then a else 0) := by
                apply Finset.sum_congr rfl; intro σ'' hσ''
                have : ¬ σ'' < τ := by simp only [Finset.mem_Icc] at hσ''; omega
                by_cases h5 : σ'' = τ'
                · rw [h5] at this ⊢; simp [hy', this]
                · simp [hy', this, h5]
              rw [hx, hy, Finset.sum_add_distrib, Finset.sum_ite_eq']; ring
            have hlowx : ∀ σ, (∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j ∧
                  ¬ I.wgrid τ ≤ I.price i c j then x' i c j else 0) =
                (1 - s) * ∑ i ∈ batchSet I k, ∑ c, if I.wgrid σ ≤ I.price i c j ∧
                  ¬ I.wgrid τ ≤ I.price i c j then xk i c j else 0 := by
              intro σ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
              by_cases h : I.wgrid σ ≤ I.price i c j ∧ ¬ I.wgrid τ ≤ I.price i c j
              · rw [if_pos h, if_pos h, hx']; dsimp only; rw [if_pos ⟨rfl, h.2⟩]
              · rw [if_neg h, if_neg h, mul_zero]
            have hlowy : ∀ σ, ∑ σ'' ∈ Finset.Ico σ τ, y' j σ'' = (1 - s) * ∑ σ'' ∈ Finset.Ico σ τ, yk j σ'' := by
              intro σ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ'' h
              have : σ'' < τ := (Finset.mem_Ico.1 h).2
              simp [hy', this]
            have hother : ∀ j', j' ≠ j → ∀ σ, levelH I k x' y' j' σ = levelH I k xk yk j' σ := by
              intro j' hj' σ
              unfold levelH
              simp only [hx', hy', hj', false_and, ↓reduceIte]
            have hlow1 : ∀ σ, 1 ≤ σ → σ ≤ τ → levelH I k x' y' j σ =
                levelH I k xk yk j σ + s * (1 - levelH I k xk yk j σ) := by
              intro σ h1 h2
              rw [hdec x' y' σ h1 h2, hdec xk yk σ h1 h2, hlowx, hlowy, hup τ le_rfl hτT, if_pos hτ', ← hsa]
              ring
            have hfeas' : MCAStageFeasible I k η0 x' y' zk := by
              refine ⟨?_, ?_, hz0, ?_, hzb, ?_, hzs, ?_, ?_⟩
              · intro i c j'; simp only [hx']; split_ifs
                · exact mul_nonneg (sub_nonneg.2 hs1) (hx0 _ _ _)
                · exact hx0 _ _ _
              · intro j' σ; simp only [hy']; split_ifs
                · exact mul_nonneg (sub_nonneg.2 hs1) (hy0 _ _)
                · exact add_nonneg (hy0 j' σ) hapos.le
                · exact hy0 _ _
                · exact hy0 _ _
              · intro i c j' hb; simp only [hx']; split_ifs <;> simp [hxb i c j' hb]
              · intro j'
                by_cases hj' : j' = j
                · rw [hj', hcapH, hlow1 1 le_rfl hτ1]
                  have h11 := hHle 1 le_rfl
                  have := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.2 h11)
                  linarith only [this]
                · have e1 : (∑ i ∈ batchSet I k, ∑ c, x' i c j') = ∑ i ∈ batchSet I k, ∑ c, xk i c j' := by
                    simp [hx', hj']
                  have e2 : ∑ τ'' ∈ Finset.Icc 1 I.T, y' j' τ'' = ∑ τ'' ∈ Finset.Icc 1 I.T, yk j' τ'' := by
                    simp [hy', hj']
                  rw [e1, e2]; exact hcap j'
              · intro i c j' hb; simp only [hx']; split_ifs
                · have := mul_le_mul_of_nonneg_right (sub_le_self 1 hspos.le) (hx0 i c j')
                  linarith only [this, hxξ i c j' hb]
                · exact hxξ i c j' hb
              · intro j' σ hσ; simp only [hy']; split_ifs with h1 h2 h3
                · have := mul_le_mul_of_nonneg_right (sub_le_self 1 hspos.le) (hy0 j' σ)
                  linarith only [this, hyη j' σ hσ]
                · rw [h1, h3]; linarith only [hag]
                · exact hyη j' σ hσ
                · exact hyη j' σ hσ
            have hHmono : ∀ σ ∈ Finset.Icc 1 I.T, levelH I k xk yk j σ ≤ levelH I k x' y' j σ := by
              intro σ hσ
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hσ
              by_cases hστ : σ ≤ τ
              · rw [hlow1 σ h1 hστ]
                have h11 := hHle σ h1
                have := mul_nonneg hspos.le (sub_nonneg.2 h11)
                linarith only [this]
              · rw [hup σ (by omega) h2]
                split_ifs
                · linarith only [hapos]
                · rw [add_zero]
            have key := hopt x' y' zk hfeas'
            apply absurd key
            push Not
            apply Finset.sum_lt_sum
            · intro j' _
              by_cases hj' : j' = j
              · rw [hj']; apply Finset.sum_le_sum; intro σ hσ
                exact mul_le_mul_of_nonneg_left (hHmono σ hσ) (mul_nonneg (hΔ σ hσ).le (hW j σ))
              · apply le_of_eq; apply Finset.sum_congr rfl; intro σ _; rw [hother j' hj' σ]
            · refine ⟨j, Finset.mem_univ _, ?_⟩
              apply Finset.sum_lt_sum
              · intro σ hσ
                exact mul_le_mul_of_nonneg_left (hHmono σ hσ) (mul_nonneg (hΔ σ hσ).le (hW j σ))
              · refine ⟨τ, hτ, ?_⟩
                apply mul_lt_mul_of_pos_left _ (mul_pos (hΔ τ hτ) hWτ)
                rw [hup τ le_rfl hτT, if_pos hτ']
                linarith only [hapos]
          have hF3 : ∀ k (η0 W : V → ℕ → ℝ) xk yk zk,
              (∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η0 j τ) → MCAStageFeasible I k η0 xk yk zk →
              (∀ j σ, 0 ≤ W j σ) →
              (∀ x' y' z', MCAStageFeasible I k η0 x' y' z' →
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k x' y' j σ ≤
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k xk yk j σ) →
              (∀ j σ, σ ∈ Finset.Icc 1 I.T → levelH I k xk yk j σ = 1 → W j σ = 0) →
              ∀ i, I.batch i = k → ∀ c,
                (∑ j, I.ξ i c j * ∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ I.price i c j),
                    (I.wgrid σ - I.wgrid (σ - 1)) * (if levelH I k xk yk j σ < 1 then W j σ else 0)) ≤
                ∑ c', ∑ j, xk i c' j * ∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ I.price i c' j),
                    (I.wgrid σ - I.wgrid (σ - 1)) * (if levelH I k xk yk j σ < 1 then W j σ else 0) := by
            classical
            intro k η0 W xk yk zk hη0 hfeas hW0 hopt hW1' i hi c
            have hfeasP := hfeas
            obtain ⟨hx0, hy0, hz0, hxb, hzb, hcap, hzs, hxz, hyη⟩ := hfeas
            have hHle : ∀ j σ, σ ∈ Finset.Icc 1 I.T → levelH I k xk yk j σ ≤ 1 := by
              intro j σ hσ
              refine le_trans ?_ (hcap j)
              unfold levelH
              apply add_le_add
              · apply Finset.sum_le_sum; intro i' _; apply Finset.sum_le_sum; intro c' _
                split_ifs; exact le_refl _; exact hx0 _ _ _
              · apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro τ hτ; simp only [Finset.mem_Icc] at hτ hσ ⊢; omega
                · intro τ _ _; exact hy0 _ _
            have hW1 : ∀ j σ, σ ∈ Finset.Icc 1 I.T → ¬ levelH I k xk yk j σ < 1 → W j σ = 0 := by
              intro j σ hσ h
              exact hW1' j σ hσ (le_antisymm (hHle j σ hσ) (not_lt.1 h))
            have hmono : ∀ a b, a ≤ b → b ≤ I.T → I.wgrid a ≤ I.wgrid b := by
              intro a b hab hb
              induction b with
              | zero =>
                have : a = 0 := by omega
                subst this; exact le_refl _
              | succ n ih =>
                rcases Nat.eq_or_lt_of_le hab with h | h
                · rw [h]
                · exact (ih (by omega) (by omega)).trans (I.wgrid_lt n (by omega)).le
            have hiB : i ∈ batchSet I k := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
            obtain ⟨g, hg⟩ : ∃ g : V → ℝ → ℝ, g = fun j p =>
                ∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ p),
                  (I.wgrid σ - I.wgrid (σ - 1)) * W j σ := ⟨_, rfl⟩
            have hconvG : ∀ j p, (∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ p),
                (I.wgrid σ - I.wgrid (σ - 1)) * (if levelH I k xk yk j σ < 1 then W j σ else 0)) = g j p := by
              intro j p; rw [hg]; apply Finset.sum_congr rfl; intro σ hσ
              have hσ' := (Finset.mem_filter.1 hσ).1
              split_ifs with h
              · rfl
              · rw [hW1 j σ hσ' h]
            simp only [hconvG]
            by_contra hlt
            push_neg at hlt
            -- definitions
            obtain ⟨lowx, hlowx⟩ : ∃ lowx : V → ℝ → Prop, lowx = fun j p =>
                ∀ σ ∈ Finset.Icc 1 I.T, I.wgrid σ ≤ p → W j σ = 0 := ⟨_, rfl⟩
            obtain ⟨lowy, hlowy⟩ : ∃ lowy : V → ℕ → Prop, lowy = fun j τ =>
                ∀ σ ∈ Finset.Icc 1 I.T, σ ≤ τ → W j σ = 0 := ⟨_, rfl⟩
            obtain ⟨a, ha⟩ : ∃ a : V → ℝ, a = fun j => if lowx j (I.price i c j) then 0 else I.ξ i c j :=
              ⟨_, rfl⟩
            obtain ⟨Tj, hTj⟩ : ∃ Tj : V → ℝ, Tj = fun j =>
                (∑ i' ∈ batchSet I k, ∑ c', xk i' c' j) + ∑ τ ∈ Finset.Icc 1 I.T, yk j τ := ⟨_, rfl⟩
            obtain ⟨M, hM⟩ : ∃ M : V → ℝ, M = fun j =>
                (∑ i' ∈ batchSet I k, ∑ c', if lowx j (I.price i' c' j) then xk i' c' j else 0) +
                  ∑ τ ∈ Finset.Icc 1 I.T, if lowy j τ then yk j τ else 0 := ⟨_, rfl⟩
            obtain ⟨A, hA⟩ : ∃ A : V → ℝ, A = fun j =>
                if 0 < M j then a j / M j + 1 else if Tj j < 1 then a j / (1 - Tj j) else 0 := ⟨_, rfl⟩
            obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (1 + ∑ j, A j) := ⟨_, rfl⟩
            obtain ⟨r, hr⟩ : ∃ r : V → ℝ, r = fun j => if 0 < M j then s * a j / M j else 0 := ⟨_, rfl⟩
            have ha0 : ∀ j, 0 ≤ a j := by
              intro j; rw [ha]; dsimp only; split_ifs; exact le_refl _; exact I.ξ_nonneg i c j
            have haξ : ∀ j, a j ≤ I.ξ i c j := by
              intro j; rw [ha]; dsimp only; split_ifs; exact I.ξ_nonneg i c j; exact le_refl _
            have hT1 : ∀ j, Tj j ≤ 1 := by intro j; rw [hTj]; exact hcap j
            have hM0 : ∀ j, 0 ≤ M j := by
              intro j; rw [hM]; dsimp only
              apply add_nonneg
              · apply Finset.sum_nonneg; intro i' _; apply Finset.sum_nonneg; intro c' _
                split_ifs; exact hx0 _ _ _; exact le_refl _
              · apply Finset.sum_nonneg; intro τ _; split_ifs; exact hy0 _ _; exact le_refl _
            have hA0 : ∀ j, 0 ≤ A j := by
              intro j; rw [hA]; dsimp only
              split_ifs with h1 h2
              · exact add_nonneg (div_nonneg (ha0 j) h1.le) zero_le_one
              · exact div_nonneg (ha0 j) (sub_nonneg.2 (hT1 j))
              · exact le_refl _
            have hS0 : 0 ≤ ∑ j, A j := Finset.sum_nonneg (fun j _ => hA0 j)
            have hS1 : (0:ℝ) < 1 + ∑ j, A j := add_pos_of_pos_of_nonneg one_pos hS0
            have hs0 : 0 < s := by rw [hs]; exact div_pos one_pos hS1
            have hs1 : s ≤ 1 := by
              rw [hs, div_le_one hS1]; linarith only [hS0]
            have hsA : ∀ j, s * A j ≤ 1 := by
              intro j
              have hAj : A j ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_univ j)
              rw [hs, one_div_mul_eq_div, div_le_one hS1]; linarith only [hAj, hS0]
            have hr0 : ∀ j, 0 ≤ r j := by
              intro j; rw [hr]; dsimp only; split_ifs with h
              · exact div_nonneg (mul_nonneg hs0.le (ha0 j)) h.le
              · exact le_refl _
            have hrs : ∀ j, r j + s ≤ 1 := by
              intro j; rw [hr]; dsimp only; split_ifs with h
              · have := hsA j; rw [hA] at this; simp only [h, if_true] at this
                have e : s * a j / M j + s = s * (a j / M j + 1) := by ring
                linarith
              · rw [zero_add]; exact hs1
            have hMpos : ∀ j, ¬ 0 < M j → a j ≠ 0 → Tj j < 1 := by
              intro j hM0' ha'
              by_contra hT
              have hnl : ¬ lowx j (I.price i c j) := by
                intro h; apply ha'; rw [ha]; exact if_pos h
              rw [hlowx] at hnl; push_neg at hnl
              obtain ⟨σ1, hσ1, _, hWσ1⟩ := hnl
              have hex : ∃ σ, σ ∈ Finset.Icc 1 I.T ∧ W j σ ≠ 0 := ⟨σ1, hσ1, hWσ1⟩
              obtain ⟨n, hσ0, hmin⟩ : ∃ n, (n ∈ Finset.Icc 1 I.T ∧ W j n ≠ 0) ∧
                  ∀ σ, σ < n → ¬ (σ ∈ Finset.Icc 1 I.T ∧ W j σ ≠ 0) :=
                ⟨Nat.find hex, Nat.find_spec hex, fun σ h => Nat.find_min hex h⟩
              have hHσ0 : levelH I k xk yk j (n) < 1 := by
                by_contra h; exact hσ0.2 (hW1 j _ hσ0.1 h)
              have hσ0m := Finset.mem_Icc.1 hσ0.1
              have key : Tj j - levelH I k xk yk j (n) ≤ M j := by
                rw [hTj, hM]; unfold levelH; dsimp only
                have e1 : (∑ i' ∈ batchSet I k, ∑ c', xk i' c' j) -
                    (∑ i' ∈ batchSet I k, ∑ c', if I.wgrid (n) ≤ I.price i' c' j then xk i' c' j else 0)
                    ≤ ∑ i' ∈ batchSet I k, ∑ c', if lowx j (I.price i' c' j) then xk i' c' j else 0 := by
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_le_sum; intro i' _
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_le_sum; intro c' _
                  by_cases h1 : I.wgrid (n) ≤ I.price i' c' j
                  · rw [if_pos h1, sub_self]; split_ifs; exact hx0 _ _ _; exact le_refl _
                  · have hl : lowx j (I.price i' c' j) := by
                      rw [hlowx]; intro σ hσ hle
                      by_contra hW
                      have hlt' : σ < n := by
                        by_contra hge; push_neg at hge
                        exact h1 (le_trans (hmono _ _ hge (Finset.mem_Icc.1 hσ).2) hle)
                      exact hmin σ hlt' ⟨hσ, hW⟩
                    rw [if_neg h1, if_pos hl, sub_zero]
                have hfil : (Finset.Icc 1 I.T).filter (fun τ => n ≤ τ) = Finset.Icc (n) I.T := by
                  ext τ; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
                  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
                  · rintro ⟨h3, h2⟩; exact ⟨⟨le_trans hσ0m.1 h3, h2⟩, h3⟩
                have e2 : (∑ τ ∈ Finset.Icc 1 I.T, yk j τ) - ∑ τ ∈ Finset.Icc (n) I.T, yk j τ
                    ≤ ∑ τ ∈ Finset.Icc 1 I.T, if lowy j τ then yk j τ else 0 := by
                  rw [← hfil, Finset.sum_filter, ← Finset.sum_sub_distrib]
                  apply Finset.sum_le_sum; intro τ hτ
                  by_cases h1 : n ≤ τ
                  · rw [if_pos h1, sub_self]; split_ifs; exact hy0 _ _; exact le_refl _
                  · have hl : lowy j τ := by
                      rw [hlowy]; intro σ hσ hle
                      by_contra hW
                      exact hmin σ (lt_of_le_of_lt hle (not_le.1 h1)) ⟨hσ, hW⟩
                    rw [if_neg h1, if_pos hl, sub_zero]
                linarith
              have := hT1 j
              have := hM0 j
              push_neg at hT
              linarith
            obtain ⟨x', hx'⟩ : ∃ x' : U → C → V → ℝ, x' = fun i' c' j => xk i' c' j -
                (if lowx j (I.price i' c' j) then r j * xk i' c' j else 0) +
                (if i' = i then s * ((if c' = c then a j else 0) - xk i c' j) else 0) := ⟨_, rfl⟩
            obtain ⟨y', hy'⟩ : ∃ y' : V → ℕ → ℝ, y' = fun j τ =>
                yk j τ - (if lowy j τ then r j * yk j τ else 0) := ⟨_, rfl⟩
            obtain ⟨z', hz'⟩ : ∃ z' : U → C → ℝ, z' = fun i' c' =>
                zk i' c' + (if i' = i then s * ((if c' = c then 1 else 0) - zk i c') else 0) := ⟨_, rfl⟩
            have hsumx : ∀ j, ∑ i' ∈ batchSet I k, ∑ c', x' i' c' j =
                (∑ i' ∈ batchSet I k, ∑ c', xk i' c' j) -
                  r j * (∑ i' ∈ batchSet I k, ∑ c', if lowx j (I.price i' c' j) then xk i' c' j else 0) +
                  s * (a j - ∑ c', xk i c' j) := by
              intro j
              have h3 : ∑ i' ∈ batchSet I k, ∑ c', (if i' = i then s * ((if c' = c then a j else 0) - xk i c' j) else 0)
                  = s * (a j - ∑ c', xk i c' j) := by
                rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', hiB, if_true]
                rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, if_true]
              rw [hx']; dsimp only
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              rw [h3]
              simp only [Finset.mul_sum, mul_ite, mul_zero]
            have hsumy : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, y' j τ = (∑ τ ∈ Finset.Icc 1 I.T, yk j τ) -
                r j * ∑ τ ∈ Finset.Icc 1 I.T, (if lowy j τ then yk j τ else 0) := by
              intro j; rw [hy']; dsimp only
              rw [Finset.sum_sub_distrib]; simp only [Finset.mul_sum, mul_ite, mul_zero]
            have iteLe : ∀ (P : Prop) [Decidable P] (u : ℝ), 0 ≤ u → (if P then u else 0) ≤ u := by
              intro P _ u hu; split_ifs; exact le_rfl; exact hu
            have iteNn : ∀ (P : Prop) [Decidable P] (u : ℝ), 0 ≤ u → 0 ≤ (if P then u else 0) := by
              intro P _ u hu; split_ifs; exact hu; exact le_rfl
            have hfeas' : MCAStageFeasible I k η0 x' y' z' := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i' c' j; rw [hx']; dsimp only
                have := hx0 i' c' j; have := hr0 j; have := hrs j; have := ha0 j
                by_cases hii : i' = i
                · subst hii; simp only [if_true]
                  have h1 := iteLe (lowx j (I.price i' c' j)) (r j * xk i' c' j) (mul_nonneg (hr0 j) (hx0 i' c' j))
                  have h2 := mul_nonneg hs0.le (iteNn (c' = c) (a j) (ha0 j))
                  linarith only [h1, h2, mul_nonneg (sub_nonneg.2 (hrs j)) (hx0 i' c' j)]
                · simp only [hii, if_false]
                  have h1 := iteLe (lowx j (I.price i' c' j)) (r j * xk i' c' j) (mul_nonneg (hr0 j) (hx0 i' c' j))
                  linarith only [h1, mul_nonneg (sub_nonneg.2 (hrs j)) (hx0 i' c' j), mul_nonneg hs0.le (hx0 i' c' j)]
              · intro j τ; rw [hy']; dsimp only
                have := hy0 j τ; have := hr0 j; have := hrs j
                have h1 := iteLe (lowy j τ) (r j * yk j τ) (mul_nonneg (hr0 j) (hy0 j τ))
                linarith only [h1, mul_nonneg (show (0:ℝ) ≤ 1 - r j by linarith only [hrs j, hs0]) (hy0 j τ)]
              · intro i' c'; rw [hz']; dsimp only
                have := hz0 i' c'
                by_cases hii : i' = i
                · subst hii; simp only [if_true]
                  have h2 := mul_nonneg hs0.le (iteNn (c' = c) (1:ℝ) zero_le_one)
                  linarith only [h2, mul_nonneg (sub_nonneg.2 hs1) (hz0 i' c')]
                · simp only [hii, if_false]; linarith
              · intro i' c' j hb
                have hii : i' ≠ i := by rintro rfl; exact hb hi
                rw [hx']; dsimp only; simp only [hii, if_false, hxb i' c' j hb, mul_zero, ite_self, sub_zero, add_zero]
              · intro i' c' hb
                have hii : i' ≠ i := by rintro rfl; exact hb hi
                rw [hz']; dsimp only; simp only [hii, if_false, hzb i' c' hb, add_zero]
              · intro j
                rw [hsumx j, hsumy j]
                have hX : 0 ≤ ∑ c', xk i c' j := Finset.sum_nonneg (fun c' _ => hx0 i c' j)
                have hT := hT1 j
                rw [hTj] at hT; dsimp only at hT
                have hMj := hM0 j
                rw [hM] at hMj; dsimp only at hMj
                by_cases hMp : 0 < M j
                · have hrM : r j * M j = s * a j := by
                    rw [hr]; dsimp only; rw [if_pos hMp]; exact div_mul_cancel₀ _ hMp.ne'
                  rw [hM] at hrM; dsimp only at hrM
                  linarith [mul_nonneg hs0.le hX]
                · have hr0' : r j = 0 := by rw [hr]; dsimp only; rw [if_neg hMp]
                  rw [hr0']
                  by_cases ha' : a j = 0
                  · rw [ha']; linarith [mul_nonneg hs0.le hX]
                  · have hTl := hMpos j hMp ha'
                    have hsa := hsA j
                    rw [hA] at hsa; dsimp only at hsa; rw [if_neg hMp, if_pos hTl] at hsa
                    have hpos : 0 < 1 - Tj j := sub_pos.2 hTl
                    have : s * a j ≤ 1 - Tj j := by
                      rw [mul_div_assoc', div_le_one hpos] at hsa; exact hsa
                    rw [hTj] at this; dsimp only at this
                    linarith [mul_nonneg hs0.le hX]
              · intro i' hb
                rw [hz']; dsimp only
                by_cases hii : i' = i
                · subst hii; simp only [if_true]
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
                  simp only [Finset.mem_univ, if_true]
                  have := hzs i' hb
                  linarith only [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (hzs i' hb))]
                · simp only [hii, if_false, add_zero]; exact hzs i' hb
              · intro i' c' j hb
                rw [hx', hz']; dsimp only
                have hxz' := hxz i' c' j hb
                have := hx0 i' c' j; have := hr0 j; have := hrs j; have := ha0 j
                have hξ := I.ξ_nonneg i' c' j
                by_cases hii : i' = i
                · subst hii; simp only [if_true]
                  have h1 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hxz')
                  have h2 := mul_nonneg (hr0 j) (hx0 i' c' j)
                  by_cases hcc : c' = c
                  · subst hcc
                    have h3 := mul_le_mul_of_nonneg_left (haξ j) hs0.le
                    simp only [if_true]
                    have h4 := iteNn (lowx j (I.price i' c' j)) (r j * xk i' c' j) (mul_nonneg (hr0 j) (hx0 i' c' j))
                    linarith only [h1, h3, h4]
                  · simp only [hcc, if_false]
                    have h4 := iteNn (lowx j (I.price i' c' j)) (r j * xk i' c' j) (mul_nonneg (hr0 j) (hx0 i' c' j))
                    linarith only [h1, h4]
                · simp only [hii, if_false, add_zero]
                  have h4 := iteNn (lowx j (I.price i' c' j)) (r j * xk i' c' j) (mul_nonneg (hr0 j) (hx0 i' c' j))
                  linarith only [hxz', h4]
              · intro j τ hτ
                rw [hy']; dsimp only
                have := hyη j τ hτ
                have h4 := iteNn (lowy j τ) (r j * yk j τ) (mul_nonneg (hr0 j) (hy0 j τ))
                linarith only [h4, hyη j τ hτ]
            obtain ⟨Rem, hRem⟩ : ∃ Rem : V → ℕ → ℝ, Rem = fun j σ =>
                (∑ i' ∈ batchSet I k, ∑ c', if I.wgrid σ ≤ I.price i' c' j then
                    (if lowx j (I.price i' c' j) then r j * xk i' c' j else 0) else 0) +
                  ∑ τ ∈ Finset.Icc σ I.T, (if lowy j τ then r j * yk j τ else 0) := ⟨_, rfl⟩
            obtain ⟨Uf, hUf⟩ : ∃ Uf : V → ℕ → ℝ, Uf = fun j σ =>
                ∑ c', if I.wgrid σ ≤ I.price i c' j then ((if c' = c then a j else 0) - xk i c' j) else 0 :=
              ⟨_, rfl⟩
            have hHP : ∀ j σ, levelH I k x' y' j σ = levelH I k xk yk j σ - Rem j σ + s * Uf j σ := by
              intro j σ
              have hterm : ∀ i' c', (if I.wgrid σ ≤ I.price i' c' j then x' i' c' j else 0) =
                  (if I.wgrid σ ≤ I.price i' c' j then xk i' c' j else 0) -
                  (if I.wgrid σ ≤ I.price i' c' j then
                    (if lowx j (I.price i' c' j) then r j * xk i' c' j else 0) else 0) +
                  (if i' = i then (if I.wgrid σ ≤ I.price i c' j then
                    s * ((if c' = c then a j else 0) - xk i c' j) else 0) else 0) := by
                intro i' c'
                rw [hx']; dsimp only
                by_cases hii : i' = i
                · subst hii; simp only [if_true]; split_ifs <;> ring
                · simp only [hii, if_false]; split_ifs <;> ring
              have h3 : ∑ i' ∈ batchSet I k, ∑ c', (if i' = i then (if I.wgrid σ ≤ I.price i c' j then
                    s * ((if c' = c then a j else 0) - xk i c' j) else 0) else 0) = s * Uf j σ := by
                rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', hiB, if_true]
                rw [hUf]; dsimp only; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro c' _; split_ifs <;> ring
              unfold levelH
              simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              rw [h3, hRem, hy']; dsimp only
              rw [Finset.sum_sub_distrib]; ring
            have hRem0 : ∀ j σ, σ ∈ Finset.Icc 1 I.T → W j σ * Rem j σ = 0 := by
              intro j σ hσ
              by_cases hW : W j σ = 0
              · rw [hW, zero_mul]
              · have : Rem j σ = 0 := by
                  rw [hRem]; dsimp only
                  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
                  · intro τ hτ
                    split_ifs with h
                    · exfalso; rw [hlowy] at h
                      exact hW (h σ hσ (Finset.mem_Icc.1 hτ).1)
                    · rfl
                  · intro i' _
                    apply Finset.sum_eq_zero; intro c' _
                    split_ifs with h1 h2
                    · exfalso; rw [hlowx] at h2; exact hW (h2 σ hσ h1)
                    · rfl
                    · rfl
                rw [this, mul_zero]
            have hUsum : ∀ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * Uf j σ =
                a j * g j (I.price i c j) - ∑ c', xk i c' j * g j (I.price i c' j) := by
              intro j
              rw [hUf]; dsimp only
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              have : ∀ c', ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ *
                  (if I.wgrid σ ≤ I.price i c' j then ((if c' = c then a j else 0) - xk i c' j) else 0) =
                  ((if c' = c then a j else 0) - xk i c' j) * g j (I.price i c' j) := by
                intro c'
                rw [hg]; dsimp only
                rw [Finset.sum_filter, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro σ _; split_ifs <;> ring
              rw [Finset.sum_congr rfl (fun c' _ => this c')]
              simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            have hag : ∀ j, a j * g j (I.price i c j) = I.ξ i c j * g j (I.price i c j) := by
              intro j
              rw [ha]; dsimp only
              split_ifs with h
              · have : g j (I.price i c j) = 0 := by
                  rw [hg]; dsimp only
                  apply Finset.sum_eq_zero; intro σ hσ
                  rw [Finset.mem_filter] at hσ
                  rw [hlowx] at h
                  rw [h σ hσ.1 hσ.2, mul_zero]
                rw [this]; ring
              · rfl
            have hLP := hopt x' y' z' hfeas'
            have hexp : ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k x' y' j σ =
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k xk yk j σ +
                s * ∑ j, (a j * g j (I.price i c j) - ∑ c', xk i c' j * g j (I.price i c' j)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _
              rw [← hUsum j, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro σ hσ
              rw [hHP j σ]
              have := hRem0 j σ hσ
              linear_combination (-(I.wgrid σ - I.wgrid (σ - 1))) * this
            rw [hexp] at hLP
            have hpos : 0 < ∑ j, (a j * g j (I.price i c j) - ∑ c', xk i c' j * g j (I.price i c' j)) := by
              rw [Finset.sum_sub_distrib]
              simp only [hag]
              rw [Finset.sum_comm (f := fun j c' => xk i c' j * g j (I.price i c' j))]
              linarith
            have := mul_pos hs0 hpos
            linarith
          -- (E') last stage: greedy comparison
          have hKgain : ∀ (η0 : V → ℕ → ℝ) xk yk zk,
              (∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η0 j τ) → (∀ j, ∑ τ ∈ Finset.Icc 1 I.T, η0 j τ ≤ 1) →
              IsMCAStageOptimal I K η0 xk yk zk →
              ∀ xo zo, PrimalFeasible I xo zo →
              ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                  min (1 - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ')
                    (∑ i ∈ batchSet I K, ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0) ≤
              ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                  (levelH I K xk yk j τ - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ') := by
            classical
            intro η0 xk yk zk hη0 hη1 hopt xo zo hfeas
            obtain ⟨hxo0, hzo0, hxo1, hzo1, hxoξ⟩ := hfeas
            -- grid monotonicity
            have hstrict : ∀ a b, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
              intro a b hab hb
              induction b with
              | zero => exact absurd hab (Nat.not_lt_zero a)
              | succ n ih =>
                rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
                · exact lt_trans (ih h (Nat.le_of_succ_le hb)) (I.wgrid_lt n hb)
                · subst h; exact I.wgrid_lt a hb
            have hle_iff : ∀ a b, a ≤ I.T → b ≤ I.T → (I.wgrid a ≤ I.wgrid b ↔ a ≤ b) := by
              intro a b ha hb
              constructor
              · intro h; by_contra h'
                exact absurd h (not_le.2 (hstrict b a (Nat.lt_of_not_le h') ha))
              · intro h
                rcases Nat.lt_or_eq_of_le h with h | h
                · exact (hstrict a b h hb).le
                · rw [h]
            -- levels
            let lev : U → C → V → ℕ := fun i c j => (I.price_mem i c j).choose
            have hlev : ∀ i c j, lev i c j ∈ Finset.Icc 1 I.T ∧ I.price i c j = I.wgrid (lev i c j) :=
              fun i c j => (I.price_mem i c j).choose_spec
            have hSL : ∀ i c j (f : ℕ → ℝ) (S : Finset ℕ), S ⊆ Finset.Icc 1 I.T →
                ∑ σ ∈ S, (if I.price i c j = I.wgrid σ then f σ else 0) =
                  if lev i c j ∈ S then f (lev i c j) else 0 := by
              intro i c j f S hS
              obtain ⟨hl, hp⟩ := hlev i c j
              rw [← Finset.sum_ite_eq' S (lev i c j) f]
              apply Finset.sum_congr rfl
              intro σ hσ
              have hσ' := Finset.mem_Icc.mp (hS hσ)
              have hl' := Finset.mem_Icc.mp hl
              have : I.price i c j = I.wgrid σ ↔ lev i c j = σ := by
                rw [hp]; constructor
                · intro h
                  have a1 := (hle_iff (lev i c j) σ hl'.2 hσ'.2).mp h.le
                  have a2 := (hle_iff σ (lev i c j) hσ'.2 hl'.2).mp h.ge
                  omega
                · intro h; rw [h]
              by_cases h : σ = lev i c j
              · subst h; simp [hp]
              · have h2 : ¬ I.price i c j = I.wgrid σ := fun e => h (this.mp e).symm
                simp [h, h2]
            have hKL : ∀ i c j τ, τ ∈ Finset.Icc 1 I.T → ∀ a : ℝ,
                (if I.wgrid τ ≤ I.price i c j then a else 0) =
                  if lev i c j ∈ Finset.Icc τ I.T then a else 0 := by
              intro i c j τ hτ a
              obtain ⟨hl, hp⟩ := hlev i c j
              have hl' := Finset.mem_Icc.mp hl
              have hτ' := Finset.mem_Icc.mp hτ
              by_cases h : τ ≤ lev i c j
              · rw [if_pos (by rw [hp]; exact (hle_iff _ _ hτ'.2 hl'.2).mpr h),
                  if_pos (Finset.mem_Icc.mpr ⟨h, hl'.2⟩)]
              · rw [if_neg (by rw [hp]; exact fun h' => h ((hle_iff _ _ hτ'.2 hl'.2).mp h')),
                  if_neg (fun hm => h (Finset.mem_Icc.mp hm).1)]
            have hsplit : ∀ (f : ℕ → ℝ) σ, σ ≤ I.T →
                ∑ x ∈ Finset.Icc σ I.T, f x = f σ + ∑ x ∈ Finset.Icc (σ + 1) I.T, f x := by
              intro f σ hσ
              rw [Finset.Icc_eq_cons_Ioc hσ, Finset.sum_cons]
              congr 1
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
            -- the greedy point
            let o : V → ℕ → ℝ := fun j σ =>
              ∑ i ∈ batchSet I K, ∑ c, if I.price i c j = I.wgrid σ then xo i c j else 0
            let d : V → ℕ → ℝ := fun j σ => η0 j σ + o j σ
            let Cc : V → ℕ → ℝ := fun j σ => ∑ s ∈ Finset.Icc σ I.T, d j s
            let Tt : V → ℕ → ℝ := fun j σ => min 1 (Cc j σ)
            let ρ : V → ℕ → ℝ := fun j σ => (Tt j σ - Tt j (σ + 1)) / d j σ
            let x' : U → C → V → ℝ := fun i c j => if I.batch i = K then
              ∑ σ ∈ Finset.Icc 1 I.T, (if I.price i c j = I.wgrid σ then ρ j σ * xo i c j else 0) else 0
            let y' : V → ℕ → ℝ := fun j τ => if τ ∈ Finset.Icc 1 I.T then ρ j τ * η0 j τ else 0
            let z' : U → C → ℝ := fun i c => if I.batch i = K then zo i c else 0
            have hd0 : ∀ j σ, σ ∈ Finset.Icc 1 I.T → 0 ≤ d j σ := by
              intro j σ hσ
              have h1 := hη0 j σ hσ
              have h2 : 0 ≤ o j σ := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun c _ => by
                split_ifs
                · exact hxo0 i c j
                · exact le_rfl))
              exact add_nonneg h1 h2
            have hCs : ∀ j σ, σ ≤ I.T → Cc j σ = d j σ + Cc j (σ + 1) := fun j σ hσ => hsplit (d j) σ hσ
            have hCT : ∀ j, Cc j (I.T + 1) = 0 := by
              intro j; simp only [Cc]; rw [Finset.Icc_eq_empty (by omega)]; simp
            have hgap : ∀ j σ, σ ∈ Finset.Icc 1 I.T →
                0 ≤ Tt j σ - Tt j (σ + 1) ∧ Tt j σ - Tt j (σ + 1) ≤ d j σ := by
              intro j σ hσ
              have hd := hd0 j σ hσ
              have hc := hCs j σ (Finset.mem_Icc.mp hσ).2
              show 0 ≤ min 1 (Cc j σ) - min 1 (Cc j (σ + 1)) ∧
                min 1 (Cc j σ) - min 1 (Cc j (σ + 1)) ≤ d j σ
              rw [hc]
              constructor
              · exact sub_nonneg.2 (min_le_min_left 1 (le_add_of_nonneg_left hd))
              · have := min_le_min (le_add_of_nonneg_right hd : (1:ℝ) ≤ 1 + d j σ)
                  (le_of_eq (add_comm (d j σ) (Cc j (σ + 1))))
                rw [min_add_add_right] at this
                exact sub_le_iff_le_add'.2 this
            have hρd : ∀ j σ, σ ∈ Finset.Icc 1 I.T → ρ j σ * d j σ = Tt j σ - Tt j (σ + 1) := by
              intro j σ hσ
              by_cases h : d j σ = 0
              · have hg := hgap j σ hσ; rw [h] at hg ⊢
                simp only [mul_zero]; linarith [hg.1, hg.2]
              · simp only [ρ]; rw [div_mul_cancel₀ _ h]
            have hρ01 : ∀ j σ, σ ∈ Finset.Icc 1 I.T → 0 ≤ ρ j σ ∧ ρ j σ ≤ 1 := by
              intro j σ hσ
              have hg := hgap j σ hσ
              have hd := hd0 j σ hσ
              exact ⟨div_nonneg hg.1 hd, div_le_one_of_le₀ hg.2 hd⟩
            have htele : ∀ j n τ, τ + n = I.T + 1 → 1 ≤ τ →
                ∑ σ ∈ Finset.Icc τ I.T, ρ j σ * d j σ = Tt j τ := by
              intro j n
              induction n with
              | zero =>
                intro τ hτ _
                rw [Finset.Icc_eq_empty (by omega)]
                simp only [Finset.sum_empty, Tt]
                rw [show τ = I.T + 1 by omega, hCT]; exact (min_eq_right zero_le_one).symm
              | succ n ih =>
                intro τ hτ h1
                rw [hsplit (fun σ => ρ j σ * d j σ) τ (by omega), ih (τ + 1) (by omega) (by omega),
                  hρd j τ (Finset.mem_Icc.mpr ⟨h1, by omega⟩)]
                exact sub_add_cancel _ _
            have hxsum : ∀ j (S : Finset ℕ), S ⊆ Finset.Icc 1 I.T →
                ∑ i ∈ batchSet I K, ∑ c, ∑ σ ∈ S,
                  (if I.price i c j = I.wgrid σ then ρ j σ * xo i c j else 0) =
                ∑ σ ∈ S, ρ j σ * o j σ := by
              intro j S _
              simp only [o, Finset.mul_sum, mul_ite, mul_zero]
              symm
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
            have hlev1 : ∀ i c j, I.batch i = K → x' i c j = ρ j (lev i c j) * xo i c j := by
              intro i c j hb
              simp only [x', hb, if_true]
              rw [hSL i c j (fun σ => ρ j σ * xo i c j) _ subset_rfl, if_pos (hlev i c j).1]
            have hlevel : ∀ j τ, τ ∈ Finset.Icc 1 I.T → levelH I K x' y' j τ = Tt j τ := by
              intro j τ hτ
              have hτ' := Finset.mem_Icc.mp hτ
              have hsub : Finset.Icc τ I.T ⊆ Finset.Icc 1 I.T := Finset.Icc_subset_Icc hτ'.1 le_rfl
              have e1 : ∀ i ∈ batchSet I K, ∀ c,
                  (if I.wgrid τ ≤ I.price i c j then x' i c j else 0) =
                    ∑ σ ∈ Finset.Icc τ I.T, if I.price i c j = I.wgrid σ then ρ j σ * xo i c j else 0 := by
                intro i hi c
                have hb : I.batch i = K := (Finset.mem_filter.mp hi).2
                rw [hlev1 i c j hb, hKL i c j τ hτ, hSL i c j (fun σ => ρ j σ * xo i c j) _ hsub]
              have e2 : ∑ τ' ∈ Finset.Icc τ I.T, y' j τ' = ∑ τ' ∈ Finset.Icc τ I.T, ρ j τ' * η0 j τ' := by
                apply Finset.sum_congr rfl; intro σ hσ
                simp only [y', if_pos (hsub hσ)]
              simp only [levelH]
              rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun c _ => e1 i hi c)),
                hxsum j _ hsub, e2, ← Finset.sum_add_distrib, ← htele j (I.T + 1 - τ) τ (by omega) hτ'.1]
              apply Finset.sum_congr rfl; intro σ _
              show _ = ρ j σ * (η0 j σ + o j σ); rw [mul_add, add_comm]
            have hfeasP : MCAStageFeasible I K η0 x' y' z' := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i c j
                by_cases hb : I.batch i = K
                · rw [hlev1 i c j hb]; exact mul_nonneg (hρ01 j _ (hlev i c j).1).1 (hxo0 i c j)
                · show 0 ≤ (if I.batch i = K then _ else 0); rw [if_neg hb]
              · intro j τ
                simp only [y']; split_ifs with h
                · exact mul_nonneg (hρ01 j τ h).1 (hη0 j τ h)
                · exact le_refl _
              · intro i c; simp only [z']; split_ifs
                · exact hzo0 i c
                · exact le_refl _
              · intro i c j hb; show (if I.batch i = K then _ else 0) = 0; rw [if_neg hb]
              · intro i c hb; show (if I.batch i = K then _ else 0) = 0; rw [if_neg hb]
              · intro j
                have e1 : ∀ i ∈ batchSet I K, ∀ c, x' i c j =
                    ∑ σ ∈ Finset.Icc 1 I.T, if I.price i c j = I.wgrid σ then ρ j σ * xo i c j else 0 := by
                  intro i hi c
                  have hb : I.batch i = K := (Finset.mem_filter.mp hi).2
                  simp only [x', hb, if_true]
                have e2 : ∑ τ ∈ Finset.Icc 1 I.T, y' j τ = ∑ τ ∈ Finset.Icc 1 I.T, ρ j τ * η0 j τ := by
                  apply Finset.sum_congr rfl; intro σ hσ
                  simp only [y', if_pos hσ]
                rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun c _ => e1 i hi c)),
                  hxsum j _ subset_rfl, e2, ← Finset.sum_add_distrib]
                have := htele j I.T 1 (by omega) le_rfl
                have h3 : ∑ σ ∈ Finset.Icc 1 I.T, (ρ j σ * o j σ + ρ j σ * η0 j σ) =
                    ∑ σ ∈ Finset.Icc 1 I.T, ρ j σ * d j σ := by
                  apply Finset.sum_congr rfl; intro σ _
                  show _ = ρ j σ * (η0 j σ + o j σ); rw [mul_add, add_comm]
                rw [h3, this]; exact min_le_left _ _
              · intro i hb; simp only [z', hb, if_true]; exact hzo1 i
              · intro i c j hb
                rw [hlev1 i c j hb]; simp only [z', hb, if_true]
                have := (hρ01 j _ (hlev i c j).1).2
                have h2 : ρ j (lev i c j) * xo i c j ≤ xo i c j :=
                  mul_le_of_le_one_left (hxo0 i c j) this
                exact h2.trans (hxoξ i c j)
              · intro j τ hτ
                simp only [y', if_pos hτ]
                exact mul_le_of_le_one_left (hη0 j τ hτ) (hρ01 j τ hτ).2
            have hL := hLINK η0 xk yk zk hopt x' y' z' hfeasP
            have hO : ∀ j τ, τ ∈ Finset.Icc 1 I.T →
                (∑ i ∈ batchSet I K, ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0) =
                  ∑ σ ∈ Finset.Icc τ I.T, o j σ := by
              intro j τ hτ
              have hτ' := Finset.mem_Icc.mp hτ
              have hsub : Finset.Icc τ I.T ⊆ Finset.Icc 1 I.T := Finset.Icc_subset_Icc hτ'.1 le_rfl
              have e1 : ∀ i c, (if I.wgrid τ ≤ I.price i c j then xo i c j else 0) =
                  ∑ σ ∈ Finset.Icc τ I.T, if I.price i c j = I.wgrid σ then xo i c j else 0 := by
                intro i c
                rw [hKL i c j τ hτ, hSL i c j (fun _ => xo i c j) _ hsub]
              simp only [e1, o]
              symm
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
            have hterm : ∀ j τ, τ ∈ Finset.Icc 1 I.T →
                (I.wgrid τ - I.wgrid (τ - 1)) *
                  min (1 - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ')
                    (∑ i ∈ batchSet I K, ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0) =
                (I.wgrid τ - I.wgrid (τ - 1)) * 1 * levelH I K x' y' j τ -
                  (I.wgrid τ - I.wgrid (τ - 1)) * ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ' := by
              intro j τ hτ
              rw [hO j τ hτ, hlevel j τ hτ]
              have hC : Cc j τ = (∑ τ' ∈ Finset.Icc τ I.T, η0 j τ') + ∑ σ ∈ Finset.Icc τ I.T, o j σ := by
                simp only [Cc, d]; rw [Finset.sum_add_distrib]
              have : min (1 - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ') (∑ σ ∈ Finset.Icc τ I.T, o j σ) =
                  Tt j τ - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ' := by
                simp only [Tt]; rw [hC, ← min_sub_sub_right]; congr 1; ring
              rw [this]; ring
            rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun τ hτ => hterm j τ hτ))]
            have hR : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                  (levelH I K xk yk j τ - ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ') =
                ∑ τ ∈ Finset.Icc 1 I.T, ((I.wgrid τ - I.wgrid (τ - 1)) * 1 * levelH I K xk yk j τ -
                  (I.wgrid τ - I.wgrid (τ - 1)) * ∑ τ' ∈ Finset.Icc τ I.T, η0 j τ') := by
              intro j; apply Finset.sum_congr rfl; intro τ _; ring
            simp only [hR, Finset.sum_sub_distrib]
            linarith
          -- (F) assembly
          refine ⟨hEX, ?_⟩
          intro x y z η hrun
          obtain ⟨h0, hst⟩ := hrun
          clear hEX hObj hLINK
          -- grid facts
          have hmono : ∀ b a, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst
            intro b
            induction b with
            | zero => intro a h; omega
            | succ n ih =>
              intro a hab hb
              have h1 := I.wgrid_lt n (by omega)
              rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
              · exact lt_trans (ih a h (by omega)) h1
              · subst h; exact h1
          have hle_iff : ∀ σ ℓ, σ ≤ I.T → ℓ ≤ I.T → (I.wgrid σ ≤ I.wgrid ℓ ↔ σ ≤ ℓ) := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst
            intro σ ℓ hσ hℓ
            constructor
            · intro h; by_contra hc; push Not at hc; have := hmono σ ℓ hc hσ; linarith only [this, h]
            · intro h; rcases h.lt_or_eq with h | h
              · exact (hmono ℓ σ h hℓ).le
              · rw [h]
          clear hmono
          have heq_iff : ∀ σ ℓ, σ ≤ I.T → ℓ ≤ I.T → (I.wgrid σ = I.wgrid ℓ ↔ σ = ℓ) := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst
            intro σ ℓ hσ hℓ
            constructor
            · intro h; apply le_antisymm
              · exact (hle_iff σ ℓ hσ hℓ).1 h.le
              · exact (hle_iff ℓ σ hℓ hσ).1 h.ge
            · intro h; rw [h]
          have hΔpos : ∀ σ ∈ Finset.Icc 1 I.T, 0 < I.wgrid σ - I.wgrid (σ - 1) := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst hle_iff heq_iff
            intro σ hσ
            rw [Finset.mem_Icc] at hσ
            have := I.wgrid_lt (σ - 1) (by omega)
            rw [show σ - 1 + 1 = σ by omega] at this
            linarith only [this]
          have hsub : ∀ τ ∈ Finset.Icc 1 I.T, Finset.Icc τ I.T ⊆ Finset.Icc 1 I.T := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst hle_iff heq_iff hΔpos
            intro τ hτ
            rw [Finset.mem_Icc] at hτ
            exact Finset.Icc_subset_Icc hτ.1 le_rfl
          have hsumind : ∀ (p : ℝ) τ, (∃ ℓ ∈ Finset.Icc 1 I.T, p = I.wgrid ℓ) → τ ∈ Finset.Icc 1 I.T →
              ∀ a : ℝ, ∑ τ' ∈ Finset.Icc τ I.T, (if p = I.wgrid τ' then a else 0) =
                if I.wgrid τ ≤ p then a else 0 := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hst hΔpos hsub
            intro p τ ⟨ℓ, hℓ, hp⟩ hτ a
            rw [Finset.mem_Icc] at hℓ hτ
            subst hp
            rw [Finset.sum_congr rfl (g := fun τ' => if ℓ = τ' then a else 0)]
            · rw [Finset.sum_ite_eq]
              have hm : (ℓ ∈ Finset.Icc τ I.T) ↔ I.wgrid τ ≤ I.wgrid ℓ := by
                rw [Finset.mem_Icc, hle_iff τ ℓ hτ.2 hℓ.2]; exact ⟨fun h => h.1, fun h => ⟨h, hℓ.2⟩⟩
              by_cases h : I.wgrid τ ≤ I.wgrid ℓ
              · rw [if_pos (hm.2 h), if_pos h]
              · rw [if_neg (mt hm.1 h), if_neg h]
            · intro τ' hτ'
              rw [Finset.mem_Icc] at hτ'
              by_cases h : ℓ = τ'
              · subst h; simp
              · rw [if_neg h, if_neg (mt (heq_iff ℓ τ' hℓ.2 hτ'.2).1 h)]
          clear hle_iff heq_iff
          have hpm : ∀ i c j, ∃ ℓ ∈ Finset.Icc 1 I.T, I.price i c j = I.wgrid ℓ := I.price_mem
          -- run facts
          have hηnn : ∀ k, k ≤ K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, 0 ≤ η k j τ := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain hΔpos hsub hsumind hpm
            intro k
            induction k with
            | zero => intro _ j τ hτ; rw [h0 j τ hτ]
            | succ n ih =>
              intro hn j τ hτ
              obtain ⟨hopt, heta⟩ := hst (n + 1) (by omega) hn
              obtain ⟨hx0, hy0, -⟩ := hopt.1
              rw [heta j τ hτ]
              unfold etaNext
              apply add_nonneg
              · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
                split_ifs
                · exact hx0 _ _ _
                · exact le_refl 0
              · exact hy0 _ _
          obtain ⟨H, hHdef⟩ : ∃ H : ℕ → V → ℕ → ℝ, ∀ k j τ, H k j τ = ∑ τ' ∈ Finset.Icc τ I.T, η k j τ' :=
            ⟨fun k j τ => ∑ τ' ∈ Finset.Icc τ I.T, η k j τ', fun _ _ _ => rfl⟩
          have hHlev : ∀ k, 1 ≤ k → k ≤ K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T,
              H k j τ = levelH I k (x k) (y k) j τ := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hΔpos hηnn
            intro k h1 h2 j τ hτ
            rw [hHdef, Finset.sum_congr rfl (fun τ' hτ' => (hst k h1 h2).2 j τ' (hsub τ hτ hτ'))]
            unfold etaNext levelH
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            exact hsumind _ τ (hpm i c j) hτ _
          clear hsumind hpm
          have hH0 : ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, H 0 j τ = 0 := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain hst hΔpos hηnn hHlev
            intro j τ hτ
            rw [hHdef]
            exact Finset.sum_eq_zero (fun τ' hτ' => h0 j τ' (hsub τ hτ hτ'))
          have hHb : ∀ k, k ≤ K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, 0 ≤ H k j τ ∧ H k j τ ≤ 1 := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain h0 hΔpos
            intro k hk j τ hτ
            constructor
            · rw [hHdef]; exact Finset.sum_nonneg (fun τ' hτ' => hηnn k hk j τ' (hsub τ hτ hτ'))
            · rcases Nat.eq_zero_or_pos k with h | h
              · subst h; rw [hH0 j τ hτ]; exact zero_le_one
              · rw [hHlev k h hk j τ hτ]
                obtain ⟨hx0, hy0, -, -, -, hcap, -⟩ := (hst k h hk).1.1
                refine le_trans ?_ (hcap j)
                unfold levelH
                apply add_le_add
                · apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
                  split_ifs
                  · exact le_rfl
                  · exact hx0 _ _ _
                · exact Finset.sum_le_sum_of_subset_of_nonneg (hsub τ hτ) (fun _ _ _ => hy0 _ _)
          clear hsub h0
          have hf01 : ∀ k, k ≤ K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T,
              0 ≤ regPoly K k (H k j τ) ∧ regPoly K k (H k j τ) ≤ 1 :=
            fun k hk j τ hτ => hP0 k hk _ (hHb k hk j τ hτ).1 (hHb k hk j τ hτ).2
          have hΓ : 0 < gammaK K ∧ gammaK K ≤ 1 := by
            clear hP0 hP1 hSEQ hAbel hLIN hF2 hF3 hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hf01
            unfold gammaK
            have hK0 : (1:ℝ) ≤ K := Nat.one_le_cast.mpr hK
            have hq : 0 < 1 / (K:ℝ) := one_div_pos.mpr (by linarith only [hK0])
            have hq1 : 1 / (K:ℝ) ≤ 1 := div_le_one_of_le₀ hK0 (by linarith only [hK0])
            have h1 : 0 ≤ 1 - 1 / (K:ℝ) := by linarith only [hq1]
            exact ⟨by linarith only [pow_lt_one₀ h1 (by linarith only [hq]) (by omega : K ≠ 0)],
              by linarith only [pow_nonneg h1 K]⟩
          obtain ⟨hΓpos, hΓle⟩ := hΓ
          have hreg1 : ∀ k, k ≤ K → regPoly K k 1 = 1 := by
            clear hSEQ hAbel hLIN hF2 hF3 hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hf01 hΓpos hΓle
            intro k hk
            have a := hP0 k hk 1 zero_le_one le_rfl
            have b := hP1 k hk 1 zero_le_one le_rfl
            have : ¬ regPoly K k 1 < 1 := fun h => lt_irrefl _ (b.1 h)
            exact le_antisymm a.2 (not_lt.1 this)
          have hbinGen : ∀ (h o : ℕ → ℝ), h 0 = 0 → (∀ k, k < K → 0 ≤ h k ∧ h k ≤ 1) →
              (∀ k, k + 1 < K → h k ≤ h (k + 1)) → (∀ k, 0 ≤ o k) →
              o K + ∑ k ∈ Finset.Icc 1 (K - 1), o k ≤ 1 →
              gammaK K * (o K + ∑ k ∈ Finset.Icc 1 (K - 1), o k) ≤
                (∑ k ∈ Finset.Icc 1 (K - 1), (h k - h (k - 1)) * regPoly K k (h k)) +
                (∑ k ∈ Finset.Icc 1 (K - 1), (1 - regPoly K k (h k)) * o k) +
                min (1 - h (K - 1)) (o K) := by
            intro h o h0 hb hm ho hS
            clear hP1 hAbel hLIN hF2 hF3 hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hf01 hΓpos
            have hterm : ∀ k ∈ Finset.Icc 1 (K - 1), 0 ≤ (h k - h (k - 1)) * regPoly K k (h k) := by
              intro k hk
              rw [Finset.mem_Icc] at hk
              have e := hm (k - 1) (by omega)
              rw [Nat.sub_add_cancel hk.1] at e
              have hb' := hb k (by omega)
              exact mul_nonneg (sub_nonneg.2 e) (hP0 k (by omega) _ hb'.1 hb'.2).1
            have hseq := hSEQ (fun k' => if k' < K then h k' else 1)
              (by show (if 0 < K then h 0 else 1) = 0; rw [if_pos (by omega)]; exact h0)
              (by
                intro k hk
                show 0 ≤ (if k < K then h k else 1) ∧ (if k < K then h k else 1) ≤ 1
                split_ifs with hk'
                · exact hb k hk'
                · exact ⟨zero_le_one, le_rfl⟩)
              (by
                intro k hk
                show (if k < K then h k else 1) ≤ (if k + 1 < K then h (k + 1) else 1)
                rw [if_pos hk]
                split_ifs with h2
                · exact hm k h2
                · exact (hb k hk).2)
            have hpart : ∀ k, k < K →
                ∑ k' ∈ Finset.Icc 1 k, ((if k' < K then h k' else 1) - (if k' - 1 < K then h (k' - 1) else 1)) *
                  regPoly K k' (if k' < K then h k' else 1) =
                ∑ k' ∈ Finset.Icc 1 k, (h k' - h (k' - 1)) * regPoly K k' (h k') := by
              intro k hk
              refine Finset.sum_congr rfl (fun k' hk' => ?_)
              rw [Finset.mem_Icc] at hk'
              rw [if_pos (by omega : k' < K), if_pos (by omega : k' - 1 < K)]
            obtain ⟨a', ha'⟩ : ∃ a', a' = ∑ k ∈ Finset.Icc 1 (K - 1), (h k - h (k - 1)) * regPoly K k (h k) :=
              ⟨_, rfl⟩
            have ha0 : 0 ≤ a' := ha' ▸ Finset.sum_nonneg hterm
            have hi : ∀ k ∈ Finset.Icc 1 (K - 1), gammaK K - a' ≤ 1 - regPoly K k (h k) := by
              intro k hk
              rw [Finset.mem_Icc] at hk
              have h1 : gammaK K - 1 + regPoly K k (if k < K then h k else 1) ≤ _ := hseq k (by omega)
              rw [hpart k (by omega), if_pos (by omega : k < K)] at h1
              have h2 : ∑ k' ∈ Finset.Icc 1 k, (h k' - h (k' - 1)) * regPoly K k' (h k') ≤ a' :=
                ha' ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hk.2)
                  (fun k' hk' _ => hterm k' hk')
              linarith only [h1, h2]
            have hIcc : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
              ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
            have hnot : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
            have hii : gammaK K ≤ a' + (1 - h (K - 1)) := by
              have h1 : gammaK K - 1 + regPoly K K (if K < K then h K else 1) ≤ _ := hseq K le_rfl
              rw [hIcc, Finset.sum_insert hnot, hpart (K - 1) (by omega), if_neg (lt_irrefl K),
                if_pos (by omega : K - 1 < K), hreg1 K le_rfl, ← ha'] at h1
              linarith only [h1]
            have hB : (gammaK K - a') * ∑ k ∈ Finset.Icc 1 (K - 1), o k ≤
                ∑ k ∈ Finset.Icc 1 (K - 1), (1 - regPoly K k (h k)) * o k := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hi k hk) (ho k))
            rw [← ha']
            have hs0 : 0 ≤ ∑ k ∈ Finset.Icc 1 (K - 1), o k := Finset.sum_nonneg (fun k _ => ho k)
            generalize (∑ k ∈ Finset.Icc 1 (K - 1), (1 - regPoly K k (h k)) * o k) = B at hB ⊢
            generalize (∑ k ∈ Finset.Icc 1 (K - 1), o k) = s at hs0 hS hB ⊢
            have ho0 := ho K
            generalize o K = oK at ho0 hS hB ⊢
            have hhK := hb (K - 1) (by omega)
            generalize h (K - 1) = hK1 at hhK hii ⊢
            have hΓ1 := hΓle
            rcases min_cases (1 - hK1) oK with ⟨hm, hc⟩ | ⟨hm, hc⟩
            · rw [hm]
              have P1 : a' * s ≤ a' * (1 - oK) := mul_le_mul_of_nonneg_left (by linarith only [hS]) ha0
              rcases le_or_gt (gammaK K) a' with hga | hga
              · have P2 : gammaK K * oK ≤ a' * oK := mul_le_mul_of_nonneg_right hga ho0
                linarith only [hB, P1, P2, hhK.2]
              · have P2 : (gammaK K - a') * oK ≤ (gammaK K - a') * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith only [hS, hs0]) (by linarith only [hga])
                linarith only [hB, P1, P2, hii]
            · rw [hm]
              have P1 : a' * s ≤ a' * 1 := mul_le_mul_of_nonneg_left (by linarith only [hS, ho0]) ha0
              have P2 : gammaK K * oK ≤ 1 * oK := mul_le_mul_of_nonneg_right hΓ1 ho0
              linarith only [hB, P1, P2]
          clear hP0 hSEQ hΓle
          obtain ⟨g, hgdef⟩ : ∃ g : ℕ → V → ℝ → ℝ, ∀ k j p, g k j p =
              ∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ p),
                (I.wgrid σ - I.wgrid (σ - 1)) * (1 - regPoly K k (H k j σ)) :=
            ⟨fun k j p => ∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ p),
                (I.wgrid σ - I.wgrid (σ - 1)) * (1 - regPoly K k (H k j σ)), fun _ _ _ => rfl⟩
          have hg0 : ∀ k, k ≤ K → ∀ j p, 0 ≤ g k j p := by
            clear hP1 hAbel hLIN hF2 hF3 hKgain hst hηnn hHdef hHlev hH0 hHb hΓpos hreg1 hbinGen
            intro k hk j p
            rw [hgdef]
            apply Finset.sum_nonneg
            intro σ hσ
            have hσ' := (Finset.mem_filter.1 hσ).1
            exact mul_nonneg (hΔpos σ hσ').le (sub_nonneg.2 (hf01 k hk j σ hσ').2)
          have hstage : ∀ k, 1 ≤ k → k < K →
              (∀ j, ∀ τ ∈ Finset.Icc 1 I.T, regPoly K k (H k j τ) < 1 →
                ∀ τ' ∈ Finset.Icc τ I.T, y k j τ' = η (k - 1) j τ') ∧
              (∀ i, I.batch i = k → ∀ c, (∑ j, I.ξ i c j * g k j (I.price i c j)) ≤
                ∑ c', ∑ j, x k i c' j * g k j (I.price i c' j)) := by
            intro k h1 h2
            clear hAbel hKgain hΔpos hHdef hH0 hΓpos hbinGen hg0
            have hopt := (hst k h1 h2.le).1
            have hη := hηnn (k - 1) (by omega)
            obtain ⟨W, hWdef⟩ : ∃ W : V → ℕ → ℝ, ∀ j σ, W j σ = if σ ∈ Finset.Icc 1 I.T then
                1 - regPoly K k (levelH I k (x k) (y k) j σ) else 0 := ⟨_, fun _ _ => rfl⟩
            have hW0 : ∀ j σ, 0 ≤ W j σ := by
              intro j σ
              rw [hWdef]
              split_ifs with hσ
              · rw [← hHlev k h1 h2.le j σ hσ]; linarith only [(hf01 k h2.le j σ hσ).2]
              · exact le_rfl
            have e : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ),
                (∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k x' y' j σ) =
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) *
                  (1 - regPoly K k (levelH I k (x k) (y k) j σ)) * levelH I k x' y' j σ :=
              fun x' y' => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ hσ => by
                rw [hWdef, if_pos hσ]))
            have hOPT : ∀ x' y' z', MCAStageFeasible I k (η (k - 1)) x' y' z' →
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ * levelH I k x' y' j σ ≤
                ∑ j, ∑ σ ∈ Finset.Icc 1 I.T, (I.wgrid σ - I.wgrid (σ - 1)) * W j σ *
                  levelH I k (x k) (y k) j σ := by
              intro x' y' z' hf
              rw [e, e]
              exact hLIN k h1 h2 _ _ _ _ hopt x' y' z' hf
            refine ⟨fun j τ hτ hf => ?_, fun i hi c => ?_⟩
            · have hb := hHb k h2.le j τ hτ
              have hlt : H k j τ < 1 := (hP1 k h2.le _ hb.1 hb.2).1 hf
              refine hF2 k (η (k - 1)) W (x k) (y k) (z k) hη hopt.1 hW0 hOPT j τ hτ
                (by rw [← hHlev k h1 h2.le j τ hτ]; exact hlt) ?_
              rw [hWdef, if_pos hτ, ← hHlev k h1 h2.le j τ hτ]; linarith only [hf]
            · have hz : ∀ j σ, σ ∈ Finset.Icc 1 I.T → levelH I k (x k) (y k) j σ = 1 → W j σ = 0 := by
                intro j σ hσ he; rw [hWdef, if_pos hσ, he, hreg1 k h2.le]; ring
              have := hF3 k (η (k - 1)) W (x k) (y k) (z k) hη hopt.1 hW0 hOPT hz i hi c
              have hconv : ∀ j p, (∑ σ ∈ (Finset.Icc 1 I.T).filter (fun σ => I.wgrid σ ≤ p),
                  (I.wgrid σ - I.wgrid (σ - 1)) *
                    (if levelH I k (x k) (y k) j σ < 1 then W j σ else 0)) = g k j p := by
                intro j p
                rw [hgdef]
                refine Finset.sum_congr rfl (fun σ hσ => ?_)
                have hσ' := (Finset.mem_filter.1 hσ).1
                rw [← hHlev k h1 h2.le j σ hσ']
                congr 1
                split_ifs with hl
                · rw [hWdef, if_pos hσ', hHlev k h1 h2.le j σ hσ']
                · have hb := hHb k h2.le j σ hσ'
                  have : H k j σ = 1 := le_antisymm hb.2 (not_lt.1 hl)
                  rw [this, hreg1 k h2.le]; ring
              simp only [hconv] at this
              exact this
          clear hLIN hF2 hF3 hreg1
          have hX0 : ∀ k, 1 ≤ k → k ≤ K → ∀ j τ,
              0 ≤ ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then x k i c j else 0) := by
            clear hP1 hAbel hKgain hΔpos hηnn hHdef hHlev hH0 hHb hf01 hΓpos hbinGen hgdef hg0 hstage
            intro k h1 h2 j τ
            obtain ⟨hx0, -⟩ := (hst k h1 h2).1.1
            apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
            split_ifs
            · exact hx0 _ _ _
            · exact le_rfl
          have hHX : ∀ k, 1 ≤ k → k < K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, regPoly K k (H k j τ) < 1 →
              H k j τ = (∑ i ∈ batchSet I k, ∑ c, if I.wgrid τ ≤ I.price i c j then x k i c j else 0) +
                H (k - 1) j τ := by
            clear hP1 hAbel hKgain hst hΔpos hηnn hH0 hHb hf01 hΓpos hbinGen hgdef hg0 hX0
            intro k h1 h2 j τ hτ hf
            have hy := (hstage k h1 h2).1 j τ hτ hf
            rw [hHlev k h1 h2.le j τ hτ, hHdef (k - 1)]
            unfold levelH
            congr 1
            exact Finset.sum_congr rfl hy
          have hmonoH : ∀ k, 1 ≤ k → k < K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, H (k - 1) j τ ≤ H k j τ := by
            clear hAbel hKgain hst hΔpos hηnn hHdef hHlev hH0 hf01 hΓpos hbinGen hgdef hg0 hstage
            intro k h1 h2 j τ hτ
            by_cases hf : regPoly K k (H k j τ) < 1
            · rw [hHX k h1 h2 j τ hτ hf]
              linarith only [hX0 k h1 h2.le j τ]
            · have hb := hHb k h2.le j τ hτ
              have : ¬ H k j τ < 1 := fun h => hf ((hP1 k h2.le _ hb.1 hb.2).2 h)
              have hb' := hHb (k - 1) (by omega) j τ hτ
              linarith only [not_lt.1 this, hb'.2]
          clear hP1 hX0
          have hsplit : ∀ k, 1 ≤ k → k < K → ∀ j, ∀ τ ∈ Finset.Icc 1 I.T,
              (1 - regPoly K k (H k j τ)) * (H k j τ - H (k - 1) j τ) =
              (1 - regPoly K k (H k j τ)) *
                ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then x k i c j else 0) := by
            clear hAbel hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hΓpos hbinGen hgdef hg0 hstage hmonoH
            intro k h1 h2 j τ hτ
            by_cases hf : regPoly K k (H k j τ) < 1
            · rw [hHX k h1 h2 j τ hτ hf]; ring
            · have : regPoly K k (H k j τ) = 1 := le_antisymm (hf01 k h2.le j τ hτ).2 (not_lt.1 hf)
              rw [this]; ring
          clear hf01 hHX
          have hswap : ∀ k (xx : U → C → V → ℝ),
              (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) *
                ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then xx i c j else 0))) =
              ∑ i ∈ batchSet I k, ∑ c, ∑ j, xx i c j * g k j (I.price i c j) := by
            clear hAbel hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hΓpos hbinGen hg0 hstage hmonoH hsplit
            intro k xx
            have eL : ∀ j τ, (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) *
                ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then xx i c j else 0)) =
                ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then
                  xx i c j * ((I.wgrid τ - I.wgrid (τ - 1)) * (1 - regPoly K k (H k j τ))) else 0) := by
              intro j τ
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              split_ifs <;> ring
            have eR : ∀ i c j, xx i c j * g k j (I.price i c j) =
                ∑ τ ∈ Finset.Icc 1 I.T, (if I.wgrid τ ≤ I.price i c j then
                  xx i c j * ((I.wgrid τ - I.wgrid (τ - 1)) * (1 - regPoly K k (H k j τ))) else 0) := by
              intro i c j
              rw [hgdef, Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun τ _ => ?_)
              split_ifs <;> ring
            simp only [eL, eR]
            calc _ = ∑ j, ∑ i ∈ batchSet I k, ∑ c, ∑ τ ∈ Finset.Icc 1 I.T, (if I.wgrid τ ≤ I.price i c j then
                  xx i c j * ((I.wgrid τ - I.wgrid (τ - 1)) * (1 - regPoly K k (H k j τ))) else 0) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.sum_comm]
              _ = ∑ i ∈ batchSet I k, ∑ j, ∑ c, ∑ τ ∈ Finset.Icc 1 I.T, (if I.wgrid τ ≤ I.price i c j then
                  xx i c j * ((I.wgrid τ - I.wgrid (τ - 1)) * (1 - regPoly K k (H k j τ))) else 0) :=
                  Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.sum_comm]
          clear hgdef
          have hALG : mcaALG I x y η = ∑ k ∈ Finset.Icc 1 K, ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
              (I.wgrid τ - I.wgrid (τ - 1)) * (H k j τ - H (k - 1) j τ) := by
            clear hKgain hst hΔpos hηnn hH0 hHb hΓpos hbinGen hg0 hstage hmonoH hsplit hswap
            unfold mcaALG
            refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Finset.mem_Icc] at hk
            have e1 : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * (H k j τ - H (k - 1) j τ) =
                ((∑ i ∈ batchSet I k, ∑ c, I.price i c j * x k i c j) +
                  ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * y k j τ) -
                ((∑ i ∈ batchSet I k, ∑ c, I.price i c j * (0 : U → C → V → ℝ) i c j) +
                  ∑ τ ∈ Finset.Icc 1 I.T, I.wgrid τ * η (k - 1) j τ) := by
              intro j
              rw [hAbel, hAbel, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun τ hτ => ?_)
              rw [hHlev k hk.1 hk.2 j τ hτ, hHdef (k - 1)]
              unfold levelH
              simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add]
              ring
            rw [Finset.sum_congr rfl (fun j _ => e1 j)]
            have sw : (∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x k i c j) =
                ∑ j, ∑ i ∈ batchSet I k, ∑ c, I.price i c j * x k i c j :=
              (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans Finset.sum_comm
            rw [sw]
            simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_sub,
              Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
          have hsum1 : ∀ k, k ≤ K → ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, η k j τ ≤ 1 := by
            clear hAbel hKgain hst hΔpos hηnn hHlev hH0 hΓpos hbinGen hg0 hstage hmonoH hsplit hswap hALG
            intro k hk j
            rcases Nat.eq_zero_or_pos I.T with hT | hT
            · rw [hT, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact zero_le_one
            · have := (hHb k hk j 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩)).2
              rwa [hHdef] at this
          have hcomm3 : ∀ (F : ℕ → V → ℕ → ℝ) (s : Finset ℕ),
              ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ∑ k ∈ s, F k j τ = ∑ k ∈ s, ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, F k j τ := by
            clear hAbel hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hΓpos hbinGen hg0 hstage hmonoH hsplit hswap hALG hsum1
            intro F s
            rw [show (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ∑ k ∈ s, F k j τ) =
              ∑ j, ∑ k ∈ s, ∑ τ ∈ Finset.Icc 1 I.T, F k j τ from
              Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
            exact Finset.sum_comm
          have key : ∀ xo zo, PrimalFeasible I xo zo → gammaK K * primalValue I xo ≤ mcaALG I x y η := by
            intro xo zo hpf
            clear hΓpos
            obtain ⟨hxo0, hzo0, hcapo, hzo1, hxzo⟩ := hpf
            obtain ⟨O, hOdef⟩ : ∃ O : ℕ → V → ℕ → ℝ, ∀ k j τ, O k j τ =
                ∑ i ∈ batchSet I k, ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0 :=
              ⟨_, fun _ _ _ => rfl⟩
            have hO0 : ∀ k j τ, 0 ≤ O k j τ := by
              intro k j τ
              rw [hOdef]
              apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
              split_ifs
              · exact hxo0 _ _ _
              · exact le_rfl
            have hOsum : ∀ j τ, ∑ k ∈ Finset.Icc 1 K, O k j τ ≤ 1 := by
              intro j τ
              simp only [hOdef]
              unfold batchSet
              rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 K) (g := I.batch)
                (fun i _ => I.batch_mem i)
                (fun i => ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0)]
              refine le_trans ?_ (hcapo j)
              apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
              split_ifs
              · exact le_rfl
              · exact hxo0 _ _ _
            have hprim : primalValue I xo = ∑ k ∈ Finset.Icc 1 K, ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                (I.wgrid τ - I.wgrid (τ - 1)) * O k j τ := by
              clear hKgain hst hΔpos hηnn hHdef hHlev hH0 hHb hbinGen hg0 hstage hmonoH hsplit hswap hALG hsum1 hcomm3
              unfold primalValue
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 K) (g := I.batch)
                (fun i _ => I.batch_mem i)]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              have sw : (∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * xo i c j) =
                  ∑ j, ∑ i ∈ batchSet I k, ∑ c, I.price i c j * xo i c j :=
                (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans Finset.sum_comm
              refine sw.trans (Finset.sum_congr rfl (fun j _ => ?_))
              have := hAbel k xo (fun _ _ => 0) j
              simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
              rw [this]
              refine Finset.sum_congr rfl (fun τ _ => ?_)
              rw [hOdef]
              unfold levelH
              simp only [Finset.sum_const_zero, add_zero]
            have hstageK : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                  min (1 - H (K - 1) j τ) (O K j τ) ≤
                ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * (H K j τ - H (K - 1) j τ) := by
              clear hAbel hΔpos hH0 hHb hbinGen hg0 hstage hmonoH hsplit hswap hALG hcomm3 hO0 hOsum hprim
              have := hKgain (η (K - 1)) (x K) (y K) (z K) (hηnn (K - 1) (by omega)) (hsum1 (K - 1) (by omega))
                (hst K hK le_rfl).1 xo zo ⟨hxo0, hzo0, hcapo, hzo1, hxzo⟩
              calc _ = ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                    min (1 - ∑ τ' ∈ Finset.Icc τ I.T, η (K - 1) j τ')
                      (∑ i ∈ batchSet I K, ∑ c, if I.wgrid τ ≤ I.price i c j then xo i c j else 0) := by
                    simp only [hHdef, hOdef]
                _ ≤ _ := this
                _ = _ := by
                    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun τ hτ => ?_))
                    rw [hHlev K hK le_rfl j τ hτ, hHdef (K - 1)]
            have hstagek : ∀ k ∈ Finset.Icc 1 (K - 1),
                ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ((I.wgrid τ - I.wgrid (τ - 1)) *
                  ((H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                  (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) * O k j τ)) ≤
                ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * (H k j τ - H (k - 1) j τ) := by
              clear hAbel hKgain hΔpos hηnn hHdef hHlev hH0 hHb hbinGen hmonoH hALG hsum1 hcomm3 hOsum hprim hstageK
              intro k hk
              rw [Finset.mem_Icc] at hk
              have h1 : 1 ≤ k := hk.1
              have h2 : k < K := by omega
              have e1 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * (H k j τ - H (k - 1) j τ) =
                  ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ((I.wgrid τ - I.wgrid (τ - 1)) *
                    ((H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                  (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) *
                    ∑ i ∈ batchSet I k, ∑ c, (if I.wgrid τ ≤ I.price i c j then x k i c j else 0))) := by
                refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun τ hτ => ?_))
                rw [← hsplit k h1 h2 j τ hτ]; ring
              rw [e1]
              simp only [Finset.sum_add_distrib]
              refine add_le_add le_rfl ?_
              have e3 : ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                  ((1 - regPoly K k (H k j τ)) * O k j τ) =
                  ∑ i ∈ batchSet I k, ∑ c, ∑ j, xo i c j * g k j (I.price i c j) := by
                simp only [hOdef]; exact hswap k xo
              rw [e3, hswap k (x k)]
              apply Finset.sum_le_sum
              intro i hi
              have hbi : I.batch i = k := (Finset.mem_filter.1 hi).2
              have hR : 0 ≤ ∑ c', ∑ j, x k i c' j * g k j (I.price i c' j) := by
                obtain ⟨hx0, -⟩ := (hst k h1 h2.le).1.1
                apply Finset.sum_nonneg; intro c _; apply Finset.sum_nonneg; intro j _
                exact mul_nonneg (hx0 _ _ _) (hg0 k h2.le _ _)
              calc ∑ c, ∑ j, xo i c j * g k j (I.price i c j)
                  ≤ ∑ c, zo i c * ∑ j, I.ξ i c j * g k j (I.price i c j) := by
                    apply Finset.sum_le_sum; intro c _
                    rw [Finset.mul_sum]
                    apply Finset.sum_le_sum; intro j _
                    have := mul_le_mul_of_nonneg_right (hxzo i c j) (hg0 k h2.le j (I.price i c j))
                    linarith only [this]
                _ ≤ ∑ c, zo i c * ∑ c', ∑ j, x k i c' j * g k j (I.price i c' j) := by
                    apply Finset.sum_le_sum; intro c _
                    exact mul_le_mul_of_nonneg_left ((hstage k h1 h2).2 i hbi c) (hzo0 i c)
                _ = (∑ c, zo i c) * ∑ c', ∑ j, x k i c' j * g k j (I.price i c' j) := by
                    rw [Finset.sum_mul]
                _ ≤ 1 * ∑ c', ∑ j, x k i c' j * g k j (I.price i c' j) :=
                    mul_le_mul_of_nonneg_right (hzo1 i) hR
                _ = _ := one_mul _
            have hIcc : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
              ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
            have hnot : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
            have hbin : ∀ j, ∀ τ ∈ Finset.Icc 1 I.T, gammaK K * ∑ k ∈ Finset.Icc 1 K, O k j τ ≤
                (∑ k ∈ Finset.Icc 1 (K - 1), (H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                (∑ k ∈ Finset.Icc 1 (K - 1), (1 - regPoly K k (H k j τ)) * O k j τ) +
                min (1 - H (K - 1) j τ) (O K j τ) := by
              clear hAbel hKgain hst hΔpos hηnn hHdef hHlev hg0 hstage hsplit hswap hALG hsum1 hcomm3 hprim hstageK hstagek
              intro j τ hτ
              have hS := hOsum j τ
              rw [hIcc, Finset.sum_insert hnot] at hS ⊢
              exact hbinGen (fun k => H k j τ) (fun k => O k j τ) (hH0 j τ hτ)
                (fun k hk => hHb k hk.le j τ hτ)
                (fun k hk => by
                  have e := hmonoH (k + 1) (by omega) hk j τ hτ
                  rwa [Nat.add_sub_cancel] at e)
                (fun k => hO0 k j τ) hS
            have hΔ0 : ∀ τ ∈ Finset.Icc 1 I.T, 0 ≤ I.wgrid τ - I.wgrid (τ - 1) := fun τ hτ => (hΔpos τ hτ).le
            calc gammaK K * primalValue I xo
                = ∑ k ∈ Finset.Icc 1 K, ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                    gammaK K * ((I.wgrid τ - I.wgrid (τ - 1)) * O k j τ) := by
                  rw [hprim]; simp only [Finset.mul_sum]
              _ = ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ∑ k ∈ Finset.Icc 1 K,
                    gammaK K * ((I.wgrid τ - I.wgrid (τ - 1)) * O k j τ) :=
                  (hcomm3 (fun k j τ => gammaK K * ((I.wgrid τ - I.wgrid (τ - 1)) * O k j τ)) _).symm
              _ = ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                    (gammaK K * ∑ k ∈ Finset.Icc 1 K, O k j τ) := by
                  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun τ _ => ?_))
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  ring
              _ ≤ ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                    ((∑ k ∈ Finset.Icc 1 (K - 1), (H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                    (∑ k ∈ Finset.Icc 1 (K - 1), (1 - regPoly K k (H k j τ)) * O k j τ) +
                    min (1 - H (K - 1) j τ) (O K j τ)) := by
                  apply Finset.sum_le_sum; intro j _
                  apply Finset.sum_le_sum; intro τ hτ
                  exact mul_le_mul_of_nonneg_left (hbin j τ hτ) (hΔ0 τ hτ)
              _ = (∑ j, ∑ τ ∈ Finset.Icc 1 I.T, ∑ k ∈ Finset.Icc 1 (K - 1),
                    ((I.wgrid τ - I.wgrid (τ - 1)) * ((H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                     (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) * O k j τ))) +
                  ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                    min (1 - H (K - 1) j τ) (O K j τ) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun τ _ => ?_)
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  ring
              _ = (∑ k ∈ Finset.Icc 1 (K - 1), ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                    ((I.wgrid τ - I.wgrid (τ - 1)) * ((H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                     (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) * O k j τ))) +
                  ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) *
                    min (1 - H (K - 1) j τ) (O K j τ) := by
                  rw [hcomm3 (fun k j τ =>
                    (I.wgrid τ - I.wgrid (τ - 1)) * ((H k j τ - H (k - 1) j τ) * regPoly K k (H k j τ)) +
                     (I.wgrid τ - I.wgrid (τ - 1)) * ((1 - regPoly K k (H k j τ)) * O k j τ))]
              _ ≤ (∑ k ∈ Finset.Icc 1 (K - 1), ∑ j, ∑ τ ∈ Finset.Icc 1 I.T,
                    (I.wgrid τ - I.wgrid (τ - 1)) * (H k j τ - H (k - 1) j τ)) +
                  ∑ j, ∑ τ ∈ Finset.Icc 1 I.T, (I.wgrid τ - I.wgrid (τ - 1)) * (H K j τ - H (K - 1) j τ) :=
                  add_le_add (Finset.sum_le_sum hstagek) hstageK
              _ = mcaALG I x y η := by
                  rw [hALG, hIcc, Finset.sum_insert hnot]; ring
          unfold mcaOPT
          rw [← le_div_iff₀' hΓpos]
          apply csSup_le
          · refine ⟨_, ⟨((0 : U → C → V → ℝ), (0 : U → C → ℝ)), ?_, rfl⟩⟩
            refine ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun j => ?_, fun i => ?_, fun i c j => ?_⟩
            · simp only [Pi.zero_apply, Finset.sum_const_zero]; exact zero_le_one
            · simp only [Pi.zero_apply, Finset.sum_const_zero]; exact zero_le_one
            · simp only [Pi.zero_apply, mul_zero]; exact le_rfl
          · rintro v ⟨p, hp, rfl⟩
            rw [le_div_iff₀' hΓpos]
            exact key p.1 p.2 hp
