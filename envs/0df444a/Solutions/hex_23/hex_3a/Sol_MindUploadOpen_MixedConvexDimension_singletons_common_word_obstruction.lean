-- Prove2me | solution 1 for MindUploadOpen.MixedConvexDimension.singletons_common_word_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:55.569157+00:00
-- url     : https://prove2.me/submissions/7835cc95-bdd1-4a9e-b636-ff756ab9fb3f

import Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension

noncomputable section
open MindUploadOpen.MixedConvexDimension

lemma p11_realize_aux {n D : ℕ} (C : Code n) (c : Fin D → Finset (Fin n))
    (hc : ∀ k, c k ∈ C) (hsurj : ∀ s ∈ C, ∃ k, c k = s) : ConvexIn n D C := by
  classical
  let P : Space D → Fin D → Prop := fun q k => 0 < q k ∧ ∀ k', k < k' → q k' = 0
  have Puniq : ∀ q k k', P q k → P q k' → k = k' := by
    intro q k k' h h'
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd (h.2 k' hlt) (ne_of_gt h'.1)
    · exact heq
    · exact absurd (h'.2 k hgt) (ne_of_gt h.1)
  let X : Set (Space D) := {q | (∀ k, 0 ≤ q k) ∧ ∃ k, P q k}
  let U : Fin n → Set (Space D) := fun l => {q | (∀ k, 0 ≤ q k) ∧ ∃ k, P q k ∧ l ∈ c k}
  refine ⟨X, U, ?_, ?_, ?_⟩
  · intro l q hq q' hq' a b ha hb hab
    obtain ⟨hq0, k, hk, hlk⟩ := hq
    obtain ⟨hq0', k', hk', hlk'⟩ := hq'
    have hr : ∀ m, (a • q + b • q') m = a * q m + b * q' m := fun m => by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun m => ?_, ?_⟩
    · rw [hr]
      have := hq0 m; have := hq0' m; positivity
    · rcases le_total k k' with hkk | hkk
      · rcases eq_or_lt_of_le hb with hb0 | hbpos
        · refine ⟨k, ⟨?_, fun k'' hk'' => ?_⟩, hlk⟩
          · rw [hr, ← hb0]; have : a = 1 := by linarith
            rw [this]; simpa using hk.1
          · rw [hr, ← hb0, hk.2 k'' hk'']; simp
        · refine ⟨k', ⟨?_, fun k'' hk'' => ?_⟩, hlk'⟩
          · rw [hr]
            have h1 := hq0 k'
            have h2 := hk'.1
            have : 0 ≤ a * q k' := mul_nonneg ha h1
            have : 0 < b * q' k' := mul_pos hbpos h2
            linarith
          · rw [hr, hk.2 k'' (lt_of_le_of_lt hkk hk''), hk'.2 k'' hk'']; simp
      · rcases eq_or_lt_of_le ha with ha0 | hapos
        · refine ⟨k', ⟨?_, fun k'' hk'' => ?_⟩, hlk'⟩
          · rw [hr, ← ha0]; have : b = 1 := by linarith
            rw [this]; simpa using hk'.1
          · rw [hr, ← ha0, hk'.2 k'' hk'']; simp
        · refine ⟨k, ⟨?_, fun k'' hk'' => ?_⟩, hlk⟩
          · rw [hr]
            have h1 := hq0' k
            have h2 := hk.1
            have : 0 ≤ b * q' k := mul_nonneg hb h1
            have : 0 < a * q k := mul_pos hapos h2
            linarith
          · rw [hr, hk'.2 k'' (lt_of_le_of_lt hkk hk''), hk.2 k'' hk'']; simp
  · intro l q hq
    obtain ⟨h0, k, hk, -⟩ := hq
    exact ⟨h0, k, hk⟩
  · ext s
    constructor
    · rintro ⟨x, ⟨h0, k, hk⟩, hx⟩
      have hs : s = c k := by
        ext l
        rw [← hx l]
        constructor
        · rintro ⟨-, k', hk', hl⟩
          rw [Puniq x k k' hk hk']; exact hl
        · intro hl; exact ⟨h0, k, hk, hl⟩
      rw [hs]; exact hc k
    · intro hs
      obtain ⟨k, rfl⟩ := hsurj s hs
      have hnn : ∀ m, (0 : ℝ) ≤ (Pi.single k (1 : ℝ) : Space D) m := by
        intro m; by_cases h : m = k
        · subst h; simp
        · rw [Pi.single_eq_of_ne h]
      have hP : P (Pi.single k (1 : ℝ)) k := by
        refine ⟨by simp, fun k' hk' => ?_⟩
        rw [Pi.single_eq_of_ne (ne_of_gt hk')]
      refine ⟨Pi.single k 1, ⟨hnn, k, hP⟩, fun l => ?_⟩
      constructor
      · rintro ⟨-, k', hk', hl⟩
        rw [Puniq _ k k' hP hk']; exact hl
      · intro hl; exact ⟨hnn, k, hP, hl⟩

theorem solution
    (n : ℕ) (C : Code n) (i j k : Fin n) (σ : Finset (Fin n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : {i} ∈ C) (hj : {j} ∈ C) (hk : {k} ∈ C)
    (hσ : σ ∈ C) (hiσ : i ∈ σ) (hjσ : j ∈ σ) (hkσ : k ∈ σ) :
    ∃ d : ℕ, 1 < d ∧ MinimalConvexDimension n C d := by
  classical
  have hex : ∃ D, ConvexIn n D C := by
    let e := Fintype.equivFin (Finset (Fin n))
    refine ⟨Fintype.card (Finset (Fin n)),
      p11_realize_aux C (fun m => if e.symm m ∈ C then e.symm m else {i}) ?_ ?_⟩
    · intro m; split_ifs with h
      · exact h
      · exact hi
    · intro s hs; exact ⟨e s, by simp [hs]⟩
  have h0 : ¬ ConvexIn n 0 C := by
    rintro ⟨X, U, -, -, hcode⟩
    have hi' : {i} ∈ codeOf X U := hcode ▸ hi
    have hj' : {j} ∈ codeOf X U := hcode ▸ hj
    obtain ⟨x, -, hx⟩ := hi'
    obtain ⟨y, -, hy⟩ := hj'
    have hxy : x = y := Subsingleton.elim x y
    have h1 : x ∈ U i := (hx i).2 (Finset.mem_singleton_self i)
    rw [hxy] at h1
    have h2 := (hy i).1 h1
    exact hij (Finset.mem_singleton.mp h2)
  have h1 : ¬ ConvexIn n 1 C := by
    rintro ⟨X, U, hconv, -, hcode⟩
    have hi' : {i} ∈ codeOf X U := hcode ▸ hi
    have hj' : {j} ∈ codeOf X U := hcode ▸ hj
    have hk' : {k} ∈ codeOf X U := hcode ▸ hk
    have hσ' : σ ∈ codeOf X U := hcode ▸ hσ
    obtain ⟨xi, -, hxi⟩ := hi'
    obtain ⟨xj, -, hxj⟩ := hj'
    obtain ⟨xk, -, hxk⟩ := hk'
    obtain ⟨y, -, hy⟩ := hσ'
    let f : ℝ → Space 1 := fun t => fun _ => t
    have hlin : IsLinearMap ℝ f := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hf : ∀ z : Space 1, f (z 0) = z := fun z => funext fun m => by
      rw [Fin.fin_one_eq_zero m]
    have mid : ∀ l, ∀ z w v : Space 1, z ∈ U l → w ∈ U l → z 0 ≤ v 0 → v 0 ≤ w 0 →
        v ∈ U l := by
      intro l z w v hz hw h1 h2
      have hS : (f ⁻¹' U l).OrdConnected := ((hconv l).is_linear_preimage hlin).ordConnected
      have hz' : z 0 ∈ f ⁻¹' U l := by show f (z 0) ∈ U l; rw [hf]; exact hz
      have hw' : w 0 ∈ f ⁻¹' U l := by show f (w 0) ∈ U l; rw [hf]; exact hw
      have hv := hS.out hz' hw' ⟨h1, h2⟩
      have hv' : f (v 0) ∈ U l := hv
      rwa [hf] at hv'
    have hB : ∀ (xp xq : Space 1) (q : Fin n), xp ∉ U q → xq ∈ U q → y ∈ U q →
        ¬ ((y 0 ≤ xp 0 ∧ xp 0 ≤ xq 0) ∨ (xq 0 ≤ xp 0 ∧ xp 0 ≤ y 0)) := by
      rintro xp xq q hxp hxq hyq (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxp (mid q y xq xp hyq hxq h1 h2)
      · exact hxp (mid q xq y xp hxq hyq h1 h2)
    have nmem : ∀ (x : Space 1) (p q : Fin n), (∀ l, x ∈ U l ↔ l ∈ ({p} : Finset (Fin n))) →
        q ≠ p → x ∉ U q := by
      intro x p q hx hqp hxq
      exact hqp (Finset.mem_singleton.mp ((hx q).1 hxq))
    have mem : ∀ (x : Space 1) (p : Fin n), (∀ l, x ∈ U l ↔ l ∈ ({p} : Finset (Fin n))) →
        x ∈ U p := fun x p hx => (hx p).2 (Finset.mem_singleton_self p)
    have Bij := hB xi xj j (nmem xi i j hxi (Ne.symm hij)) (mem xj j hxj) ((hy j).2 hjσ)
    have Bji := hB xj xi i (nmem xj j i hxj hij) (mem xi i hxi) ((hy i).2 hiσ)
    have Bik := hB xi xk k (nmem xi i k hxi (Ne.symm hik)) (mem xk k hxk) ((hy k).2 hkσ)
    have Bki := hB xk xi i (nmem xk k i hxk hik) (mem xi i hxi) ((hy i).2 hiσ)
    have Bjk := hB xj xk k (nmem xj j k hxj (Ne.symm hjk)) (mem xk k hxk) ((hy k).2 hkσ)
    have Bkj := hB xk xj j (nmem xk k j hxk hjk) (mem xj j hxj) ((hy j).2 hjσ)
    rcases le_total (xi 0) (y 0) with h1 | h1 <;>
    rcases le_total (xj 0) (y 0) with h2 | h2 <;>
    rcases le_total (xk 0) (y 0) with h3 | h3 <;>
    rcases le_total (xi 0) (xj 0) with h4 | h4 <;>
    rcases le_total (xj 0) (xk 0) with h5 | h5 <;>
    rcases le_total (xi 0) (xk 0) with h6 | h6 <;>
    first
      | exact Bij (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bij (Or.inr ⟨by linarith, by linarith⟩)
      | exact Bji (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bji (Or.inr ⟨by linarith, by linarith⟩)
      | exact Bik (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bik (Or.inr ⟨by linarith, by linarith⟩)
      | exact Bki (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bki (Or.inr ⟨by linarith, by linarith⟩)
      | exact Bjk (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bjk (Or.inr ⟨by linarith, by linarith⟩)
      | exact Bkj (Or.inl ⟨by linarith, by linarith⟩)
      | exact Bkj (Or.inr ⟨by linarith, by linarith⟩)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun e he => Nat.find_min hex he⟩
  by_contra hle
  have hs := Nat.find_spec hex
  rcases (show Nat.find hex = 0 ∨ Nat.find hex = 1 by omega) with h | h
  · rw [h] at hs; exact h0 hs
  · rw [h] at hs; exact h1 hs
