-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:35:05.639487+00:00
-- url     : https://prove2.me/submissions/d43ffbba-64e6-4ad5-af55-4c2807e6b238

import Definitions.hex_a4.hex_44.Def_OnlineMatchFrameworks_Supplement_Algorithm3

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 3.** arXiv:1907.03963v6, Theorem 3, p.21: "Under general edge weights and known IID
arrivals, Algorithm 3 is κ(1 − 1/e)-competitive for the online bipartite matching with patience
problem, assuming we are given a solution to LP (2) with objective value at least κ · OPT_LPP(G)."

**Formalization Note.** The benchmark is the clairvoyant `OPT(G)` of p.12, and the ratio is written
as a product, which covers `OPT = 0`. -/
theorem solution {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (G : ProphetInstance U V) (hiid : G.IsIID) (κ : ℝ)
    (x : V → OnlineMatchFrameworks.Policy U → ℝ) (hx : G.IsPolicyFeasible x)
    (hval : κ * G.OPTLPP ≤ G.policyObjective x) :
    κ * (1 - 1 / Real.exp 1) * G.OPT ≤ G.ALG3 x := by
      classical
      -- basic facts on matchProb
      have mp_nonneg : ∀ (v : V) (l : List U) (i : Fin l.length), 0 ≤ (G.atType v).matchProb v l i := by
        intro v l i
        unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
        apply mul_nonneg (mul_nonneg (G.surv_nonneg _ _) _) (G.p_nonneg _ _)
        apply List.prod_nonneg
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨b, -, rfl⟩ := ha
        simp only [EdgeInstance.atType]
        linarith [G.p_le_one b v]
      have geo : ∀ (v : V) (l : List U), ∑ i : Fin l.length,
          ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v ≤ 1 := by
        intro v l
        induction l with
        | nil => simp
        | cons a l ih =>
          erw [Fin.sum_univ_succ (n := l.length)]
          simp only [List.length_cons, Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil,
            one_mul, List.get_eq_getElem, Fin.val_succ, List.take_succ_cons, List.map_cons,
            List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
          simp only [mul_assoc, ← Finset.mul_sum]
          nlinarith [G.p_le_one a v, G.p_nonneg a v]
      have mp_sum_le : ∀ (v : V) (l : List U), ∑ i : Fin l.length, (G.atType v).matchProb v l i ≤ 1 := by
        intro v l
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (geo v l)
        unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
        simp only [EdgeInstance.atType]
        have h0 : 0 ≤ ((l.take i).map fun u => 1 - G.p u v).prod := by
          apply List.prod_nonneg
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨b, -, rfl⟩ := ha
          linarith [G.p_le_one b v]
        have := G.surv_le_one v (l.take i)
        have := G.p_nonneg (l.get i) v
        nlinarith [mul_nonneg h0 (G.p_nonneg (l.get i) v)]
      have pmp_nonneg : ∀ v (l : List U) u, 0 ≤ G.policyMatchProb v l u := by
        intro v l u
        unfold EdgeInstance.policyMatchProb
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [mp_nonneg]

      have x_zero_of : ∀ v, G.expectedArrivals v = 0 → ∀ l, x v l = 0 := by
        intro v hv l
        have h := hx.type_total v
        rw [hv] at h
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hx.nonneg v l)).1 h l (Finset.mem_univ _)
      have qv_eq : ∀ t v, G.expectedArrivals v = (G.horizon : ℝ) * G.q t v := by
        intro t v
        unfold ProphetInstance.expectedArrivals
        rw [Finset.sum_congr rfl (fun s _ => hiid s t v)]
        simp
      have L1 : ∀ t v l, G.q t v * (x v l / G.expectedArrivals v) = x v l / G.horizon := by
        intro t v l
        by_cases h0 : G.q t v = 0
        · have : G.expectedArrivals v = 0 := by rw [qv_eq t v, h0, mul_zero]
          rw [x_zero_of v this l]; simp
        · have hT : (G.horizon : ℝ) ≠ 0 := by
            have := t.pos; positivity
          rw [qv_eq t v]; field_simp
      have sumx : ∑ v, ∑ l, x v l = (G.horizon : ℝ) := by
        simp only [hx.type_total, ProphetInstance.expectedArrivals]
        rw [Finset.sum_comm]; simp [G.q_sum]
      have S1 : ∀ v (l : List U) (a : U → ℝ) (A : Finset U),
          G.simulatedStep v l (fun B => ∑ u ∈ B, a u) A
            = ∑ u ∈ A, a u + ∑ u ∈ A, G.policyMatchProb v l u * (G.w u v - a u) := by
        intro v l a A
        unfold ProphetInstance.simulatedStep EdgeInstance.policyMatchProb
        have h1 : ∀ i : Fin l.length, (if l.get i ∈ A then G.w (l.get i) v + ∑ u ∈ A.erase (l.get i), a u
            else ∑ u ∈ A, a u) = ∑ u ∈ A, a u + (if l.get i ∈ A then G.w (l.get i) v - a (l.get i) else 0) := by
          intro i
          split_ifs with h
          · rw [← Finset.add_sum_erase A a h]; ring
          · ring
        simp only [h1]
        have h2 : ∑ u ∈ A, (∑ i : Fin l.length, if l.get i = u then (G.atType v).matchProb v l i else 0) * (G.w u v - a u)
            = ∑ i : Fin l.length, (G.atType v).matchProb v l i * (if l.get i ∈ A then G.w (l.get i) v - a (l.get i) else 0) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ite_mul, zero_mul]
          rw [Finset.sum_ite_eq]
          split_ifs <;> simp
        rw [h2]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      set T := G.horizon with hTdef
      set Y : U → ℝ := fun u => ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, x v l * G.policyMatchProb v l.1 u with hY
      set R : U → ℝ := fun u => ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
        x v l * G.policyMatchProb v l.1 u * G.w u v with hR
      have formula : ∀ (ts : List (Fin T)) (A : Finset U), G.roundingFrom x (fun _ l => l) ts A
          = ∑ u ∈ A, R u / T * ∑ k ∈ Finset.range ts.length, (1 - Y u / T) ^ k := by
        intro ts
        induction ts with
        | nil => intro A; simp [ProphetInstance.roundingFrom]
        | cons t ts ih =>
          intro A
          rw [ProphetInstance.roundingFrom]
          have hf : G.roundingFrom x (fun _ l => l) ts = fun B => ∑ u ∈ B, (R u / T *
              ∑ k ∈ Finset.range ts.length, (1 - Y u / T) ^ k) := funext ih
          rw [hf]
          simp only [S1]
          set a : U → ℝ := fun u => R u / T * ∑ k ∈ Finset.range ts.length, (1 - Y u / T) ^ k with ha
          have e1 : ∀ v, G.q t v * ∑ l : OnlineMatchFrameworks.Policy U, x v l / G.expectedArrivals v *
              (∑ u ∈ A, a u + ∑ u ∈ A, G.policyMatchProb v l.1 u * (G.w u v - a u))
              = ∑ l : OnlineMatchFrameworks.Policy U, ∑ u ∈ A, (a u * (x v l / T) + (1 / T) * (x v l * G.policyMatchProb v l.1 u * G.w u v)
                  - (a u / T) * (x v l * G.policyMatchProb v l.1 u)) := by
            intro v
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← mul_assoc, L1, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            ring
          rw [Finset.sum_congr rfl (fun v _ => e1 v)]
          rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          rw [sumx]
          have hRu : (∑ x_1 : V, ∑ i : OnlineMatchFrameworks.Policy U, x x_1 i * G.policyMatchProb x_1 i.1 u * G.w u x_1) = R u := rfl
          have hYu : (∑ x_1 : V, ∑ i : OnlineMatchFrameworks.Policy U, x x_1 i * G.policyMatchProb x_1 i.1 u) = Y u := rfl
          rw [hRu, hYu, List.length_cons, geom_sum_succ]
          by_cases hT0 : (T : ℝ) = 0
          · simp [hT0]
          · simp only [ha]; field_simp; ring

      have ineq : ∀ (n : ℕ), 0 < n → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
          1 - 1 / Real.exp 1 ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - y / n) ^ k := by
        intro n hn y hy0 hy1
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hnpos : (0 : ℝ) < n := by linarith
        set r : ℝ := 1 - 1 / n with hr
        have hr0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hnpos]; exact hn'
        have hry : r ≤ 1 - y / n := by
          rw [hr]; have : y / n ≤ 1 / n := by gcongr
          linarith
        have h1 : ∑ k ∈ Finset.range n, r ^ k ≤ ∑ k ∈ Finset.range n, (1 - y / n) ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr0 hry k
        have h2 : (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
          have := geom_sum_mul r n
          have e : (1 / (n:ℝ)) = -(r - 1) := by rw [hr]; ring
          rw [e]; linarith
        have h3 : r ^ n ≤ 1 / Real.exp 1 := by
          have : r ≤ Real.exp (-(1 / n)) := by
            have := Real.add_one_le_exp (-(1 / (n:ℝ))); rw [hr]; linarith
          calc r ^ n ≤ Real.exp (-(1 / n)) ^ n := pow_le_pow_left₀ hr0 this n
            _ = 1 / Real.exp 1 := by
              rw [← Real.exp_nat_mul]
              have : (n : ℝ) * -(1 / n) = -1 := by field_simp
              rw [this, Real.exp_neg, one_div]
        have h4 : (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, r ^ k ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - y / n) ^ k :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have R_nonneg : ∀ u, 0 ≤ R u := fun u =>
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (hx.nonneg v l) (pmp_nonneg _ _ _)) (G.w_nonneg u v)
      have Y_nonneg : ∀ u, 0 ≤ Y u := fun u =>
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
          mul_nonneg (hx.nonneg v l) (pmp_nonneg _ _ _)
      have obj_eq : G.policyObjective x = ∑ u, R u := by
        unfold ProphetInstance.policyObjective
        simp only [hR, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm)]
        exact Finset.sum_comm
      have partA : (1 - 1 / Real.exp 1) * G.policyObjective x ≤ G.ALG3 x := by
        unfold ProphetInstance.ALG3
        rw [formula, obj_eq, Finset.mul_sum, List.length_finRange]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hT : T = 0
        · have : R u = 0 := by
            refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun l _ => ?_
            have : G.expectedArrivals v = 0 := by
              unfold ProphetInstance.expectedArrivals
              refine Finset.sum_eq_zero fun t _ => ?_
              exact absurd t.pos (by omega)
            rw [x_zero_of v this l]; simp
          rw [this]; simp
        · have := ineq T (Nat.pos_of_ne_zero hT) (Y u) (Y_nonneg u) (hx.item_le_one u)
          have := mul_le_mul_of_nonneg_left this (R_nonneg u)
          calc (1 - 1 / Real.exp 1) * R u = R u * (1 - 1 / Real.exp 1) := by ring
            _ ≤ _ := this
            _ = _ := by ring

      have claim : ∀ (σ : Fin T → V) (S : OnlineMatchFrameworks.Strategy U (Fin T)) (A : Finset U)
          (Rr : Finset (Fin T)), S.ValidFrom A Rr → ∃ F : V → OnlineMatchFrameworks.Policy U → ℝ,
          (∀ v l, 0 ≤ F v l) ∧
          (∀ v, ∑ l, F v l ≤ ∑ t ∈ Rr, if σ t = v then (1:ℝ) else 0) ∧
          (∀ u, ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, F v l * G.policyMatchProb v l.1 u ≤
            if u ∈ A then (1:ℝ) else 0) ∧
          G.clairvoyantValue σ S ≤ ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
            F v l * ∑ u, G.policyMatchProb v l.1 u * G.w u v := by
        intro σ S
        induction S with
        | done =>
          intro A Rr _
          refine ⟨fun _ _ => 0, fun _ _ => le_refl _, fun v => ?_, fun u => ?_, ?_⟩
          · simp only [Finset.sum_const_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · simp only [zero_mul, Finset.sum_const_zero]; split_ifs <;> norm_num
          · simp [ProphetInstance.clairvoyantValue]
        | visit t l g h ihg ihh =>
          intro A Rr hv
          simp only [OnlineMatchFrameworks.Strategy.ValidFrom] at hv
          obtain ⟨htR, hnd, hlA, hg, hh⟩ := hv
          obtain ⟨Fh, hFh0, hFh1, hFh2, hFh3⟩ := ihh A (Rr.erase t) hh
          have hex : ∀ u, ∃ F : V → OnlineMatchFrameworks.Policy U → ℝ, u ∈ l →
              ((∀ v l, 0 ≤ F v l) ∧
              (∀ v, ∑ l, F v l ≤ ∑ t ∈ Rr.erase t, if σ t = v then (1:ℝ) else 0) ∧
              (∀ u', ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, F v l * G.policyMatchProb v l.1 u' ≤
                if u' ∈ A.erase u then (1:ℝ) else 0) ∧
              G.clairvoyantValue σ (g u) ≤ ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
                F v l * ∑ u, G.policyMatchProb v l.1 u * G.w u v) := by
            intro u
            by_cases hu : u ∈ l
            · obtain ⟨F, hF⟩ := ihg u (A.erase u) (Rr.erase t) (hg u hu)
              exact ⟨F, fun _ => hF⟩
            · exact ⟨fun _ _ => 0, fun h => absurd h hu⟩
          choose Fg hFg using hex
          set mp : Fin l.length → ℝ := fun i => (G.atType (σ t)).matchProb (σ t) l i with hmp
          set M := ∑ i, mp i with hM
          have hmp0 : ∀ i, 0 ≤ mp i := fun i => mp_nonneg _ _ _
          have hM1 : M ≤ 1 := mp_sum_le _ _
          have hgi : ∀ i : Fin l.length, l.get i ∈ l := fun i => List.get_mem l i
          let F' : V → OnlineMatchFrameworks.Policy U → ℝ := fun v π =>
            (if v = σ t then (if π = ⟨l, hnd⟩ then 1 else 0) else 0) +
              ∑ i, mp i * Fg (l.get i) v π + (1 - M) * Fh v π
          have lin : ∀ c : V → OnlineMatchFrameworks.Policy U → ℝ,
              ∑ v, ∑ π, F' v π * c v π = c (σ t) ⟨l, hnd⟩ +
                ∑ i, mp i * (∑ v, ∑ π, Fg (l.get i) v π * c v π) + (1 - M) * ∑ v, ∑ π, Fh v π * c v π := by
            intro c
            simp only [F', add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul]
            congr 1
            congr 1
            · simp [Finset.sum_ite_eq']
            · simp only [Finset.mul_sum, mul_assoc]
              rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm), Finset.sum_comm]
            · simp only [Finset.mul_sum, mul_assoc]
          have h1M : 0 ≤ 1 - M := by linarith
          refine ⟨F', ?_, ?_, ?_, ?_⟩
          · intro v π
            refine add_nonneg (add_nonneg (by split_ifs <;> norm_num)
              (Finset.sum_nonneg fun i _ => mul_nonneg (hmp0 i) ((hFg _ (hgi i)).1 v π)))
              (mul_nonneg h1M (hFh0 v π))
          · intro v0
            have conv : ∀ F : V → OnlineMatchFrameworks.Policy U → ℝ,
                ∑ π, F v0 π = ∑ v, ∑ π, F v π * (if v = v0 then 1 else 0) := by
              intro F
              rw [Finset.sum_comm]
              simp [mul_ite]
            rw [conv, lin]
            simp only [← conv]
            set C' := ∑ t ∈ Rr.erase t, if σ t = v0 then (1:ℝ) else 0 with hC'
            calc _ ≤ (if σ t = v0 then (1:ℝ) else 0) + ∑ i, mp i * C' + (1 - M) * C' := by
                  gcongr with i
                  · exact hmp0 i
                  · exact (hFg _ (hgi i)).2.1 v0
                  · exact hFh1 v0
              _ = (if σ t = v0 then (1:ℝ) else 0) + C' := by rw [← Finset.sum_mul, ← hM]; ring
              _ = _ := Finset.add_sum_erase Rr (fun t => if σ t = v0 then (1:ℝ) else 0) htR
          · intro u
            rw [lin]
            calc _ ≤ G.policyMatchProb (σ t) l u + ∑ i, mp i * (if u ∈ A.erase (l.get i) then (1:ℝ) else 0)
                  + (1 - M) * (if u ∈ A then (1:ℝ) else 0) := by
                  gcongr with i
                  · exact hmp0 i
                  · exact (hFg _ (hgi i)).2.2.1 u
                  · exact hFh2 u
              _ ≤ _ := by
                  by_cases huA : u ∈ A
                  · have e : G.policyMatchProb (σ t) l u + ∑ i, mp i * (if u ∈ A.erase (l.get i) then (1:ℝ) else 0) = M := by
                      unfold EdgeInstance.policyMatchProb
                      rw [hM, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      by_cases hi : l[(i:ℕ)] = u
                      · simp [hi]; rfl
                      · have hi' : ¬ u = l[(i:ℕ)] := fun h => hi h.symm
                        simp [hi, hi', huA]
                    rw [e]; simp [huA]
                  · have e1 : G.policyMatchProb (σ t) l u = 0 := by
                      unfold EdgeInstance.policyMatchProb
                      refine Finset.sum_eq_zero fun i _ => ?_
                      have : l[(i:ℕ)] ≠ u := fun h => huA (h ▸ hlA _ (hgi i))
                      simp [this]
                    have e2 : ∀ i, u ∉ A.erase (l.get i) := fun i h => huA (Finset.mem_of_mem_erase h)
                    simp [e1, e2, huA]
          · rw [lin]
            simp only [ProphetInstance.clairvoyantValue]
            have e : ∑ u, G.policyMatchProb (σ t) l u * G.w u (σ t) = ∑ i, mp i * G.w (l.get i) (σ t) := by
              unfold EdgeInstance.policyMatchProb
              simp only [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [ite_mul]
              exact Or.inl rfl
            rw [e]
            have := fun i => (hFg _ (hgi i)).2.2.2
            calc _ ≤ ∑ i, mp i * (G.w (l.get i) (σ t) + ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                    Fg (l.get i) v π * ∑ u, G.policyMatchProb v π.1 u * G.w u v)
                  + (1 - M) * ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                    Fh v π * ∑ u, G.policyMatchProb v π.1 u * G.w u v := by
                  gcongr with i
                  · exact hmp0 i
                  · exact this i
              _ = _ := by simp only [mul_add, Finset.sum_add_distrib]

      have Psum : ∑ σ : Fin T → V, ∏ t, G.q t (σ t) = 1 := by
        have := Fintype.prod_sum (κ := fun _ : Fin T => V) (fun t v => G.q t v)
        simp only [G.q_sum, Finset.prod_const_one] at this
        exact this.symm
      have P_nonneg : ∀ σ : Fin T → V, 0 ≤ ∏ t, G.q t (σ t) := fun σ =>
        Finset.prod_nonneg fun t _ => G.q_nonneg _ _
      have Pmarg : ∀ t0 v0, ∑ σ : Fin T → V, (∏ t, G.q t (σ t)) * (if σ t0 = v0 then (1:ℝ) else 0) = G.q t0 v0 := by
        intro t0 v0
        have := Fintype.prod_sum (κ := fun _ : Fin T => V)
          (fun t v => G.q t v * (if t = t0 then (if v = v0 then (1:ℝ) else 0) else 1))
        calc _ = ∑ σ : Fin T → V, ∏ t, G.q t (σ t) * (if t = t0 then (if σ t = v0 then (1:ℝ) else 0) else 1) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
              simp
          _ = _ := this.symm
          _ = _ := by
              rw [Finset.prod_eq_single t0]
              · simp
              · intro b _ hb
                simp [hb, G.q_sum]
              · simp
      have objg : ∀ y : V → OnlineMatchFrameworks.Policy U → ℝ, G.policyObjective y =
          ∑ u, ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, y v l * G.policyMatchProb v l.1 u * G.w u v := by
        intro y
        unfold ProphetInstance.policyObjective
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm)]
        exact Finset.sum_comm
      have BddLP : BddAbove (G.policyObjective '' {x | G.IsPolicyFeasible x}) := by
        refine ⟨∑ u, ∑ v, G.w u v, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [objg]
        refine Finset.sum_le_sum fun u _ => ?_
        have hW : 0 ≤ ∑ v, G.w u v := Finset.sum_nonneg fun v _ => G.w_nonneg u v
        calc _ ≤ ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, y v l * G.policyMatchProb v l.1 u * ∑ v', G.w u v' := by
              gcongr with v _ l _
              · exact mul_nonneg (hy.nonneg v l) (pmp_nonneg _ _ _)
              · exact Finset.single_le_sum (f := fun v' => G.w u v') (fun v' _ => G.w_nonneg u v') (Finset.mem_univ v)
          _ = (∑ v, ∑ l : OnlineMatchFrameworks.Policy U, y v l * G.policyMatchProb v l.1 u) * ∑ v', G.w u v' := by
              simp only [Finset.sum_mul]
          _ ≤ 1 * ∑ v', G.w u v' := by gcongr; exact hy.item_le_one u
          _ = _ := one_mul _
      have pmp_nil : ∀ v u, G.policyMatchProb v [] u = 0 := by
        intro v u; simp [EdgeInstance.policyMatchProb]
      have optle : G.OPT ≤ G.OPTLPP := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hS : ∀ σ : Fin T → V, ∃ S : {S : OnlineMatchFrameworks.Strategy U (Fin T) //
            S.ValidFrom Finset.univ Finset.univ},
            (⨆ S' : {S : OnlineMatchFrameworks.Strategy U (Fin T) //
              S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S'.1) - ε < G.clairvoyantValue σ S.1 := by
          intro σ
          haveI : Nonempty {S : OnlineMatchFrameworks.Strategy U (Fin T) //
              S.ValidFrom Finset.univ Finset.univ} := ⟨⟨.done, trivial⟩⟩
          exact exists_lt_of_lt_ciSup (by linarith)
        choose S hS using hS
        have hF := fun σ => claim σ (S σ).1 Finset.univ Finset.univ (S σ).2
        choose F hF0 hF1 hF2 hF3 using hF
        set P := fun σ : Fin T → V => ∏ t, G.q t (σ t) with hP
        let xx : V → OnlineMatchFrameworks.Policy U → ℝ := fun v π => ∑ σ, P σ * F σ v π +
          (if π = ⟨[], List.nodup_nil⟩ then G.expectedArrivals v - ∑ σ, P σ * ∑ π', F σ v π' else 0)
        have cnt : ∀ v, ∑ σ, P σ * ∑ π, F σ v π ≤ G.expectedArrivals v := by
          intro v
          calc _ ≤ ∑ σ, P σ * ∑ t, (if σ t = v then (1:ℝ) else 0) := by
                gcongr with σ
                · exact P_nonneg σ
                · exact hF1 σ v
            _ = ∑ t, ∑ σ, P σ * (if σ t = v then (1:ℝ) else 0) := by
                simp only [Finset.mul_sum]; exact Finset.sum_comm
            _ = _ := by
                unfold ProphetInstance.expectedArrivals
                exact Finset.sum_congr rfl fun t _ => Pmarg t v
        have lin2 : ∀ c : V → OnlineMatchFrameworks.Policy U → ℝ, (∀ v, c v ⟨[], List.nodup_nil⟩ = 0) →
            ∑ v, ∑ π, xx v π * c v π = ∑ σ, P σ * ∑ v, ∑ π, F σ v π * c v π := by
          intro c hc
          simp only [xx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true, hc, mul_zero, Finset.sum_const_zero, add_zero]
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_congr rfl (fun v _ => Finset.sum_comm), Finset.sum_comm]
        have feas : G.IsPolicyFeasible xx := by
          refine ⟨fun u => ?_, fun v => ?_, fun v π => ?_⟩
          · rw [lin2 _ (fun v => pmp_nil v u)]
            calc _ ≤ ∑ σ, P σ * 1 := by
                  gcongr with σ
                  · exact P_nonneg σ
                  · simpa using hF2 σ u
              _ = 1 := by simp only [mul_one]; exact Psum
          · simp only [xx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum]
            ring
          · refine add_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (P_nonneg σ) (hF0 σ v π)) ?_
            split_ifs
            · linarith [cnt v]
            · exact le_refl _
        have hle : G.policyObjective xx ≤ G.OPTLPP := le_csSup BddLP ⟨xx, feas, rfl⟩
        have objxx : G.policyObjective xx = ∑ σ, P σ * ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
            F σ v π * ∑ u, G.policyMatchProb v π.1 u * G.w u v := by
          unfold ProphetInstance.policyObjective
          exact lin2 _ (fun v => by simp [pmp_nil])
        unfold ProphetInstance.OPT
        calc _ ≤ ∑ σ, P σ * (G.clairvoyantValue σ (S σ).1 + ε) := by
              gcongr with σ
              · exact P_nonneg σ
              · linarith [hS σ]
          _ = ∑ σ, P σ * G.clairvoyantValue σ (S σ).1 + ε := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP]
              rw [Psum, one_mul]
          _ ≤ G.policyObjective xx + ε := by
              rw [objxx]
              gcongr with σ
              · exact P_nonneg σ
              · exact hF3 σ
          _ ≤ _ := by linarith
      have hOPT0 : 0 ≤ G.OPT := by
        unfold ProphetInstance.OPT
        exact Finset.sum_nonneg fun σ _ => mul_nonneg (P_nonneg σ)
          (Real.iSup_nonneg' ⟨⟨.done, trivial⟩, by simp [ProphetInstance.clairvoyantValue]⟩)
      have he : 0 ≤ 1 - 1 / Real.exp 1 := by
        have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      have obj0 : 0 ≤ G.policyObjective x := obj_eq ▸ Finset.sum_nonneg fun u _ => R_nonneg u
      by_cases hκ : 0 ≤ κ
      · calc κ * (1 - 1 / Real.exp 1) * G.OPT = (1 - 1 / Real.exp 1) * (κ * G.OPT) := by ring
          _ ≤ (1 - 1 / Real.exp 1) * (κ * G.OPTLPP) := by gcongr
          _ ≤ (1 - 1 / Real.exp 1) * G.policyObjective x := by gcongr
          _ ≤ _ := partA
      · have h1 : κ * (1 - 1 / Real.exp 1) * G.OPT ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hκ)) he) hOPT0
        have h2 : 0 ≤ (1 - 1 / Real.exp 1) * G.policyObjective x := mul_nonneg he obj0
        linarith
