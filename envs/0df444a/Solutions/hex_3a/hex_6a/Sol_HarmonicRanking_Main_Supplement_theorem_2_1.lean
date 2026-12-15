-- Prove2me | solution 1 for HarmonicRanking.Main.Supplement.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:31:08.350672+00:00
-- url     : https://prove2.me/submissions/b4efe9ad-faf3-4ba1-9808-d4cb56d22a63

import Definitions.hex_4e.hex_a0.Def_HarmonicRanking_Main_Supplement_Proposals

set_option autoImplicit false

open HarmonicRanking.Main HarmonicRanking.Main.Supplement

lemma hr21_joins_back {L R : Type*} {z z' z'' : L ⊕ R} {f : L × R}
    (h1 : Joins z z' f) (h2 : Joins z' z'' f) : z'' = z := by
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a2] at b1; cases b1
  · rw [b2, a1]
  · rw [b2, a1]
  · rw [a2] at b1; cases b1

lemma hr21_bt_free (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (hpos : ∀ x ∈ Rank, 0 < h x)
    (hbt : ∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h y / (h x + h y)) : LongCycleFree g := by
  intro L R _ _ A w hw x ord hord ⟨n, z, hn, hz, hcyc⟩
  choose e he using hcyc
  let H : L ⊕ R → ℝ := fun v => h (x v)
  have Hpos : ∀ v, 0 < H v := fun v => hpos _ (x v).2
  let p : L × R → ℝ := fun f =>
    w f * H (Sum.inl f.1) * H (Sum.inr f.2) / (H (Sum.inl f.1) + H (Sum.inr f.2))
  have gain : ∀ v f, IsEndpoint v f → prospectiveGain g w x v f = p f / H v := by
    intro v f hv
    have h1 := Hpos (Sum.inl f.1)
    have h2 := Hpos (Sum.inr f.2)
    rcases hv with rfl | rfl
    · simp only [prospectiveGain, p, H] at h1 h2 ⊢
      rw [hbt _ (x _).2 _ (x _).2]
      field_simp
    · simp only [prospectiveGain, p, H] at h1 h2 ⊢
      rw [hbt _ (x _).2 _ (x _).2]
      field_simp
      ring
  have step : ∀ i, p (e i) ≤ p (e (finRotate n i)) ∧
      (p (e i) = p (e (finRotate n i)) → ord (e (finRotate n i)) ≤ ord (e i)) := by
    intro i
    obtain ⟨hj, hP⟩ := he i
    obtain ⟨-, hP'⟩ := he (finRotate n i)
    have hend : IsEndpoint (z (finRotate n i)) (e i) := by
      rcases hj with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hend' : IsEndpoint (z (finRotate n i)) (e (finRotate n i)) := hP'.2.1
    have key := hP'.2.2 (e i) hP.1 hend
    rw [gain _ _ hend, gain _ _ hend'] at key
    have hH := Hpos (z (finRotate n i))
    rcases key with hlt | ⟨heq, hle⟩
    · have : p (e i) < p (e (finRotate n i)) := (div_lt_div_iff_of_pos_right hH).1 hlt
      exact ⟨this.le, fun h => absurd h this.ne⟩
    · have : p (e i) = p (e (finRotate n i)) := (div_left_inj' hH.ne').1 heq
      exact ⟨this.le, fun _ => hle⟩
  have hpeq : ∀ i, p (e i) = p (e (finRotate n i)) := by
    have hs : ∑ i, p (e (finRotate n i)) = ∑ i, p (e i) :=
      Equiv.sum_comp (finRotate n) (fun i => p (e i))
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => (step i).1)).1 hs.symm i (Finset.mem_univ _)
  have hordeq : ∀ i, ord (e (finRotate n i)) = ord (e i) := by
    have hs : ∑ i, ord (e (finRotate n i)) = ∑ i, ord (e i) :=
      Equiv.sum_comp (finRotate n) (fun i => ord (e i))
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => (step i).2 (hpeq i))).1 hs i
      (Finset.mem_univ _)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have he0 : e (finRotate (k+3) 0) = e 0 := hord (hordeq 0)
  have j1 := (he 0).1
  have j2 := (he (finRotate (k+3) 0)).1
  rw [he0] at j2
  have := hz (hr21_joins_back j1 j2)
  have := congrArg Fin.val this
  simp [finRotate_apply, Fin.val_add] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega
lemma hr21_cycle (g : ℝ → ℝ → ℝ)
    (hg : ∀ x ∈ Rank, ∀ y ∈ Rank, 0 < g x y ∧ g x y < 1)
    (a b c : ℝ) (ha : a ∈ Rank) (hb : b ∈ Rank) (hc : c ∈ Rank)
    (hlt : g a c * g c b * g b a < g a b * g b c * g c a) : ¬ LongCycleFree g := by
  intro H
  have gab := (hg a ha b hb).1
  have gac := (hg a ha c hc).1
  have gba := (hg b hb a ha).1
  have gbc := (hg b hb c hc).1
  have gca := (hg c hc a ha).1
  have gcb := (hg c hc b hb).1
  set α := g b a / g b c with hα
  set β := g c b / g c a with hβ
  set γ := g a c / g a b with hγ
  have hα0 : 0 < α := div_pos gba gbc
  have hβ0 : 0 < β := div_pos gcb gca
  have hγ0 : 0 < γ := div_pos gac gab
  let A : Finset (Fin 3 × Fin 3) := {(0,0), (1,0), (1,1), (2,1), (2,2), (0,2)}
  let w : Fin 3 × Fin 3 → ℝ := fun e =>
    if e = (0,0) then 1 else if e = (1,0) then α else if e = (1,1) then α * β
    else if e = (2,1) then α * β * γ else if e = (2,2) then α^2 * β * γ
    else if e = (0,2) then α^2 * β^2 * γ else 0
  let ord : Fin 3 × Fin 3 → ℕ := fun e =>
    if e = (0,0) then 5 else if e = (1,0) then 4 else if e = (1,1) then 3
    else if e = (2,1) then 2 else if e = (2,2) then 1
    else if e = (0,2) then 0 else 6 + 3 * e.1.val + e.2.val
  have hord : Function.Injective ord := by decide
  let ra : Rank := ⟨a, ha⟩
  let rb : Rank := ⟨b, hb⟩
  let rc : Rank := ⟨c, hc⟩
  let x : Ranks (Fin 3) (Fin 3) := Sum.elim ![ra, rc, rb] ![rb, ra, rc]
  let z : Fin 6 → Fin 3 ⊕ Fin 3 :=
    ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2]
  have hw : ∀ e, 0 ≤ w e := by
    intro e; simp only [w]; split_ifs <;> positivity
  have s0 : g a c * (α^2*β^2*γ) < g a b := by
    have hP : 0 < g a c * g c b * g b a := by positivity
    have e1 : g a c * (α^2*β^2*γ) = g a b * ((g a c * g c b * g b a) / (g a b * g b c * g c a))^2 := by
      rw [hα, hβ, hγ]; field_simp
    rw [e1]
    have hq : (g a c * g c b * g b a) / (g a b * g b c * g c a) < 1 :=
      (div_lt_one (by positivity)).2 hlt
    have hq0 : 0 < (g a c * g c b * g b a) / (g a b * g b c * g c a) := by positivity
    have : ((g a c * g c b * g b a) / (g a b * g b c * g c a))^2 < 1 := by nlinarith
    nlinarith
  have t1 : g b c * α = g b a := by rw [hα]; field_simp
  have t2 : g c a * (α*β) = g c b * α := by rw [hβ]; field_simp
  have t3 : g a b * (α*β*γ) = g a c * (α*β) := by rw [hγ]; field_simp
  have t4 : g b c * (α^2*β*γ) = g b a * (α*β*γ) := by rw [hα]; field_simp
  have t5 : g c a * (α^2*β^2*γ) = g c b * (α^2*β*γ) := by rw [hβ]; field_simp
  apply H (Fin 3) (Fin 3) A w hw x ord hord
  refine ⟨6, z, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i
  · refine ⟨(0,0), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)
  · refine ⟨(1,0), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)
  · refine ⟨(1,1), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)
  · refine ⟨(2,1), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)
  · refine ⟨(2,2), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)
  · refine ⟨(0,2), by simp [Joins, z, finRotate_apply], by simp [A], by simp [IsEndpoint, z], ?_⟩
    intro e' he' hend
    simp [A] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEndpoint, z] at hend <;> simp [prospectiveGain, x, w, ord, ra, rb, rc, z] <;>
      first | linarith | (right; linarith)

theorem solution (g : ℝ → ℝ → ℝ)
    (hg : ∀ x ∈ Rank, ∀ y ∈ Rank, 0 < g x y ∧ g x y < 1)
    (hcomp : ∀ x ∈ Rank, ∀ y ∈ Rank, g x y + g y x = 1) :
    (LongCycleFree g ↔
      ∃ h : ℝ → ℝ, (∀ x ∈ Rank, 0 < h x) ∧
        ∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h y / (h x + h y)) ∧
    (∀ h h' : ℝ → ℝ, (∀ x ∈ Rank, 0 < h x) →
      (∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h y / (h x + h y)) →
      (∀ x ∈ Rank, 0 < h' x) →
      (∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h' y / (h' x + h' y)) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Rank, h' x = c * h x) := by
  have h0 : (0 : ℝ) ∈ Rank := ⟨le_rfl, by norm_num⟩
  refine ⟨⟨fun hfree => ?_, fun ⟨h, hpos, hbt⟩ => hr21_bt_free g h hpos hbt⟩, ?_⟩
  · have key : ∀ a ∈ Rank, ∀ b ∈ Rank, ∀ c ∈ Rank,
        g a b * g b c * g c a = g a c * g c b * g b a := by
      intro a ha b hb c hc
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hr21_cycle g hg a c b ha hc hb h1 hfree
      · exact hr21_cycle g hg a b c ha hb hc h1 hfree
    refine ⟨fun t => g 0 t / g t 0, fun t ht => div_pos (hg 0 h0 t ht).1 (hg t ht 0 h0).1, ?_⟩
    intro x hx y hy
    have E := key 0 h0 x hx y hy
    have hyx : g y x = 1 - g x y := by linarith [hcomp x hx y hy]
    have p1 := (hg 0 h0 x hx).1
    have p2 := (hg x hx 0 h0).1
    have p3 := (hg 0 h0 y hy).1
    have p4 := (hg y hy 0 h0).1
    rw [hyx] at E
    simp only
    rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination E
  · intro h h' hp hbt hp' hbt'
    refine ⟨h' 0 / h 0, div_pos (hp' 0 h0) (hp 0 h0), ?_⟩
    intro x hx
    have e1 := hbt 0 h0 x hx
    have e2 := hbt' 0 h0 x hx
    rw [e1] at e2
    have := hp 0 h0
    have := hp x hx
    have := hp' 0 h0
    have := hp' x hx
    field_simp at e2 ⊢
    linear_combination -e2
