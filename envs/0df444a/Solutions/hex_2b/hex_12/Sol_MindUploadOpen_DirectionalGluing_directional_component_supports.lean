-- Prove2me | solution 1 for MindUploadOpen.DirectionalGluing.directional_component_supports
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T14:26:03.95065+00:00
-- url     : https://prove2.me/submissions/0c59bf7d-d347-46d2-83f6-270ae2b5d054

import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find

open MindUploadOpen.CTLNGrowth MindUploadOpen.DirectionalGluing
open scoped BigOperators

set_option linter.unusedVariables false in
private theorem component_menu_cert
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hpartition : Partition P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n)) (hσ : FixedSupportIn B ε δ θ Finset.univ σ) :
    ∀ i, σ ∩ P i = ∅ ∨ FixedSupportIn B ε δ θ (P i) (σ ∩ P i) := by
  classical
  intro i
  by_cases hem : σ ∩ P i = ∅
  · exact Or.inl hem
  right
  let U := σ ∩ P i
  let V := σ \ P i
  let A := systemMatrix B ε δ
  have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
  obtain ⟨a, ha⟩ := hU
  have haσ : a ∈ σ := (Finset.mem_inter.mp ha).1
  have haP : a ∈ P i := (Finset.mem_inter.mp ha).2
  rcases hσ with ⟨_, x, _, hxpos, hxOn, hxOff⟩
  have hδ := hlegal.2.1
  have hε1 : ε < 1 := hlegal.2.2.trans ((div_lt_iff₀ (by linarith)).2 (by linarith))
  have hA (j k : Fin n) : 0 < A j k := by
    change 0 < systemMatrix B ε δ j k
    unfold systemMatrix
    split
    · exact zero_lt_one
    · split <;> linarith
  have hcol (k : Fin n) (hk : k ∈ P i) (j : Fin n) (hj : j ∉ P i) : A k j = A a j := by
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    have haj : a ≠ j := fun e => hj (e ▸ haP)
    change systemMatrix B ε δ k j = systemMatrix B ε δ a j
    rcases hsimple i j hj with hall | hnone
    · simp [systemMatrix, hkj, haj, (hall k hk).2, (hall a haP).2]
    · have hfalse (l : Fin n) (hl : l ∈ P i) : B l j = true := by
        cases e : B l j with
        | false => exact (hnone l hl ⟨fun he => hj (he.symm ▸ hl), e⟩).elim
        | true => rfl
      simp [systemMatrix, hkj, haj, hfalse k hk, hfalse a haP]
  let C := ∑ j ∈ V, A a j * x j
  have hsdiff : σ \ U = V := by
    ext j
    simp [U, V]
  have hsplit (k : Fin n) (hk : k ∈ P i) :
      (∑ j ∈ σ, A k j * x j) = (∑ j ∈ U, A k j * x j) + C := by
    have hs := Finset.sum_sdiff (f := fun j => A k j * x j)
      (show U ⊆ σ from Finset.inter_subset_left)
    rw [hsdiff] at hs
    have hc : (∑ j ∈ V, A k j * x j) = C := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcol k hk j (Finset.mem_sdiff.mp hj).2]
    rw [hc] at hs
    linarith
  let b := θ - C
  have haOn : (∑ j ∈ U, A a j * x j) = b := by
    have hh := hxOn a haσ
    change (∑ j ∈ σ, A a j * x j) = θ at hh
    rw [hsplit a haP] at hh
    dsimp [b]
    linarith
  have hb : 0 < b := by
    rw [← haOn]
    exact Finset.sum_pos (fun j hj => mul_pos (hA a j) (hxpos j (Finset.mem_inter.mp hj).1)) ⟨a, ha⟩
  let q := θ / b
  have hq : 0 < q := div_pos hθ hb
  have hqb : q * b = θ := div_mul_cancel₀ θ hb.ne'
  let y (j : Fin n) := if j ∈ U then q * x j else 0
  have hySum (k : Fin n) : (∑ j ∈ U, A k j * y j) = q * (∑ j ∈ U, A k j * x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [y, if_pos hj]
    ring
  change FixedSupportIn B ε δ θ (P i) U
  refine ⟨Finset.inter_subset_right, y, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [y, hj]
  · intro j hj
    simpa [y, hj] using mul_pos hq (hxpos j (Finset.mem_inter.mp hj).1)
  · intro k hk
    change (∑ j ∈ U, A k j * y j) = θ
    rw [hySum, ← hqb]
    congr 1
    have hglob := hxOn k (Finset.mem_inter.mp hk).1
    change (∑ j ∈ σ, A k j * x j) = θ at hglob
    rw [hsplit k (Finset.mem_inter.mp hk).2] at hglob
    dsimp [b]
    linarith
  · intro k hk hkU
    have hkσ : k ∉ σ := fun h => hkU (Finset.mem_inter.mpr ⟨h, hk⟩)
    have hglob := hxOff k (Finset.mem_univ _) hkσ
    change θ ≤ ∑ j ∈ σ, A k j * x j at hglob
    rw [hsplit k hk] at hglob
    have hl : b ≤ ∑ j ∈ U, A k j * x j := by
      dsimp [b]
      linarith
    change θ ≤ ∑ j ∈ U, A k j * y j
    rw [hySum, ← hqb]
    exact mul_le_mul_of_nonneg_left hl hq.le


private theorem nextComponent_injective {N : ℕ} :
    Function.Injective (@nextComponent N) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  have h := congrArg Fin.val hab
  change (a.val + 1) % (N + 1) = (b.val + 1) % (N + 1) at h
  apply Fin.ext
  by_cases ha' : a.val + 1 < N + 1
  · rw [Nat.mod_eq_of_lt ha'] at h
    by_cases hb' : b.val + 1 < N + 1
    · rw [Nat.mod_eq_of_lt hb'] at h
      omega
    · have he : b.val + 1 = N + 1 := by omega
      rw [he, Nat.mod_self] at h
      omega
  · have he : a.val + 1 = N + 1 := by omega
    rw [he, Nat.mod_self] at h
    by_cases hb' : b.val + 1 < N + 1
    · rw [Nat.mod_eq_of_lt hb'] at h
      omega
    · omega

private theorem follows_empty {N : ℕ} (Q : Fin (N + 1) → Prop)
    [DecidablePred Q] (a b : Fin (N + 1)) (ha : ¬ Q a) (hb : Q b) :
    ∃ p, ¬ Q p ∧ Q (nextComponent p) := by
  let walk (t : ℕ) : Fin (N + 1) :=
    ⟨(a.val + t) % (N + 1), Nat.mod_lt _ (Nat.zero_lt_succ N)⟩
  have hzero : walk 0 = a := by
    apply Fin.ext
    change (a.val + 0) % (N + 1) = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  have hstep (t : ℕ) : nextComponent (walk t) = walk (t + 1) := by
    apply Fin.ext
    change ((a.val + t) % (N + 1) + 1) % (N + 1) =
      (a.val + (t + 1)) % (N + 1)
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hex : ∃ t, Q (walk t) := by
    let t := b.val + (N + 1) - a.val
    have hsum : a.val + t = b.val + (N + 1) := by
      dsimp [t]
      have h := a.isLt
      omega
    have ht : walk t = b := by
      apply Fin.ext
      change (a.val + t) % (N + 1) = b.val
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    exact ⟨t, ht ▸ hb⟩
  have hmin := Nat.find_spec hex
  cases ht : Nat.find hex with
  | zero =>
      rw [ht, hzero] at hmin
      exact (ha hmin).elim
  | succ t =>
      have hp : ¬ Q (walk t) := Nat.find_min hex (by omega)
      rw [ht] at hmin
      exact ⟨walk t, hp, hstep t ▸ hmin⟩

private theorem not_dominates_active {n : ℕ} (B : NonEdgeMatrix n) (ε δ θ : ℝ)
    (he : 0 < ε) (hd : 0 < δ) (σ : Finset (Fin n))
    (hσ : FixedSupportIn B ε δ θ Finset.univ σ)
    (j k : Fin n) (hj : j ∈ σ) (hdom : GraphicalDominates B σ k j) : False := by
  classical
  obtain ⟨_, x, _, hpos, hactive, hinactive⟩ := hσ
  obtain ⟨_, harrow, hjk, hkj⟩ := hdom
  have ejk := hjk hj
  have hjne : j ≠ k := ejk.1
  have hs : systemMatrix B ε δ k j < systemMatrix B ε δ j j := by
    simp [systemMatrix, hjne.symm, ejk.2, he]
  have hrow (u : Fin n) (hu : u ∈ σ) :
      systemMatrix B ε δ k u ≤ systemMatrix B ε δ j u := by
    by_cases huj : u = j
    · subst u
      exact hs.le
    by_cases huk : u = k
    · subst u
      have ht : B j k = true := by
        cases hb : B j k with
        | false => exact (hkj hu ⟨huj, hb⟩).elim
        | true => rfl
      simpa [systemMatrix, (Ne.symm huj), ht] using hd.le
    · cases hju : B j u with
      | false =>
          have hku := (harrow u hu huj huk ⟨huj, hju⟩).2
          simp [systemMatrix, (Ne.symm huj), (Ne.symm huk), hju, hku]
      | true =>
          cases hku : B k u with
          | true => simp [systemMatrix, (Ne.symm huj), (Ne.symm huk), hju, hku]
          | false =>
              simp only [systemMatrix, (Ne.symm huj), (Ne.symm huk), hju, hku,
                if_false, if_true, Bool.false_eq_true]
              linarith
  have hlt : (∑ u ∈ σ, systemMatrix B ε δ k u * x u) <
      ∑ u ∈ σ, systemMatrix B ε δ j u * x u := by
    apply Finset.sum_lt_sum
    · intro u hu
      exact mul_le_mul_of_nonneg_right (hrow u hu) (hpos u hu).le
    · exact ⟨j, hj, mul_lt_mul_of_pos_right hs (hpos j hj)⟩
  have hklower : θ ≤ ∑ u ∈ σ, systemMatrix B ε δ k u * x u := by
    by_cases hk : k ∈ σ
    · exact (hactive k hk).ge
    · exact hinactive k (Finset.mem_univ _) hk
  exact (not_lt_of_ge hklower) (hactive j hj ▸ hlt)

theorem solution
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hcycle : DirectionalCycle B P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n)) (hσ : FixedSupportIn B ε δ θ Finset.univ σ) :
    ∀ i, FixedSupportIn B ε δ θ (P i) (σ ∩ P i) := by
  classical
  obtain ⟨hpart, hdir, hedge⟩ := hcycle
  have hnonempty : σ.Nonempty := by
    by_contra! h
    have hσe : σ = ∅ := h
    obtain ⟨v, _⟩ := hpart.1 (0 : Fin (N + 1))
    obtain ⟨_, x, _, _, _, hlow⟩ := hσ
    have ht := hlow v (Finset.mem_univ _) (by simp [hσe])
    simp [hσe] at ht
    linarith
  have hparts : ∀ i, (σ ∩ P i).Nonempty := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := hnonempty
    obtain ⟨i, hbi, _⟩ := hpart.2 b
    obtain ⟨p, hp, hpn⟩ := follows_empty (fun i => (σ ∩ P i).Nonempty)
      a i ha ⟨b, Finset.mem_inter.mpr ⟨hb, hbi⟩⟩
    let i' := nextComponent p
    let S := P i' ∪ P (nextComponent i')
    let T := σ ∩ S
    have hsubset : T ⊆ S := Finset.inter_subset_right
    have hnsubset : ¬ T ⊆ P (nextComponent i') := by
      obtain ⟨v, hv⟩ := hpn
      obtain ⟨hvs, hvi⟩ := Finset.mem_inter.mp hv
      intro hm
      have hvt : v ∈ T := Finset.mem_inter.mpr ⟨hvs, Finset.mem_union_left _ hvi⟩
      exact (Finset.disjoint_left.mp (hdir i').2.2.1) hvi (hm hvt)
    obtain ⟨j, hj, k, _, hgraph⟩ := (hdir i').2.2.2 T hsubset hnsubset
    have hjT : j ∈ T := (Finset.mem_inter.mp hj).1
    have hjPi : j ∈ P i' := (Finset.mem_inter.mp hj).2
    have hjσ : j ∈ σ := (Finset.mem_inter.mp hjT).1
    have huniq (r : Fin (N + 1)) (hr : j ∈ P r) : r = i' := by
      obtain ⟨w, _, hw⟩ := hpart.2 j
      exact (hw r hr).trans (hw i' hjPi).symm
    have hlocal (u : Fin n) (hu : u ∈ σ) (e : Edge B u j) : u ∈ T := by
      obtain ⟨r, hur, hjr⟩ := hedge u j e
      apply Finset.mem_inter.mpr
      refine ⟨hu, ?_⟩
      rcases Finset.mem_union.mp hjr with h | h
      · rwa [huniq r h] at hur
      · have hre : r = p := nextComponent_injective (huniq (nextComponent r) h)
        subst r
        rcases Finset.mem_union.mp hur with hup | hui
        · exact (hp ⟨u, Finset.mem_inter.mpr ⟨hu, hup⟩⟩).elim
        · exact Finset.mem_union_left _ hui
    have hglobal : GraphicalDominates B σ k j := by
      refine ⟨Or.inl hjσ, ?_, fun _ => hgraph.2.2.1 hjT, ?_⟩
      · intro u hu hneJ hneK e
        exact hgraph.2.1 u (hlocal u hu e) hneJ hneK e
      · intro hk e
        exact hgraph.2.2.2 (hlocal k hk e) e
    exact not_dominates_active B ε δ θ hlegal.1 hlegal.2.1 σ hσ j k hjσ hglobal
  intro i
  rcases component_menu_cert n N B hB ε δ θ hlegal hθ hnd P hpart hsimple σ hσ i with hem | hf
  · exact ((hparts i).ne_empty hem).elim
  · exact hf
