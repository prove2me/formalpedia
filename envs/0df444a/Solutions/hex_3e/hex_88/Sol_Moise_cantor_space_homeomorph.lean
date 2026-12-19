-- Prove2me | solution 1 for Moise.cantor_space_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T12:35:08.785784+00:00
-- url     : https://prove2.me/submissions/27aa0317-4a05-42b5-a5f9-57cb5a6b5520

import Mathlib
set_option autoImplicit false
open scoped Classical
namespace MoiseCH

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

theorem perfect_split (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) {A : Set X} (hA : IsClopen A)
    (hne : A.Nonempty) : ∃ S, IsClopen S ∧ S ⊆ A ∧ S.Nonempty ∧ (A \ S).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have : ∃ y ∈ A, y ≠ x := by
    by_contra h
    push Not at h
    have : A = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    exact hX x (this ▸ hA.isOpen)
  obtain ⟨y, hy, hyx⟩ := this
  have hopen : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  obtain ⟨B, hB, hxB, hBU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1
    (hopen.mem_nhds (show x ∈ ({y}ᶜ : Set X) from fun h => hyx h.symm))
  refine ⟨A ∩ B, hA.inter hB, Set.inter_subset_left, ⟨x, hx, hxB⟩, ⟨y, hy, ?_⟩⟩
  rintro ⟨-, h⟩
  exact hBU h rfl

theorem sep_family [SecondCountableTopology X] (hne : Nonempty X) :
    ∃ b : ℕ → Set X, (∀ n, IsClopen (b n)) ∧ ∀ x y : X, x ≠ y → ∃ n, x ∈ b n ∧ y ∉ b n := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  let c : Set X × Set X → Set X := fun p =>
    if h : ∃ c, IsClopen c ∧ p.1 ⊆ c ∧ c ⊆ p.2 then h.choose else ∅
  have hcc : ∀ p, IsClopen (c p) := by
    intro p
    by_cases h : ∃ c, IsClopen c ∧ p.1 ⊆ c ∧ c ⊆ p.2
    · simp only [c, dif_pos h]; exact h.choose_spec.1
    · simp only [c, dif_neg h]; exact isClopen_empty
  have hcount : (insert (∅ : Set X) (c '' (B ×ˢ B))).Countable :=
    (((hBc.prod hBc).image c)).insert _
  obtain ⟨f, hf⟩ := hcount.exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨f, ?_, ?_⟩
  · intro n
    have : f n ∈ insert (∅ : Set X) (c '' (B ×ˢ B)) := hf ▸ Set.mem_range_self n
    rcases this with h | ⟨p, -, hp⟩
    · rw [h]; exact isClopen_empty
    · rw [← hp]; exact hcc p
  · intro x y hxy
    have hopen : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    obtain ⟨O', hO', hxO', hO'U⟩ := hB.exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set X) from fun h => hxy h) hopen
    obtain ⟨C, hC, hxC, hCU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1
      ((hB.isOpen hO').mem_nhds hxO')
    obtain ⟨O, hO, hxO, hOC⟩ := hB.exists_subset_of_mem_open hxC hC.isOpen
    have hex : ∃ c, IsClopen c ∧ O ⊆ c ∧ c ⊆ O' := ⟨C, hC, hOC, hCU⟩
    have hmem : c (O, O') ∈ insert (∅ : Set X) (c '' (B ×ˢ B)) :=
      Or.inr ⟨(O, O'), ⟨hO, hO'⟩, rfl⟩
    rw [hf] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hs : c (O, O') = hex.choose := dif_pos hex
    have h1 := hex.choose_spec
    refine ⟨n, ?_, ?_⟩
    · rw [hn, hs]; exact h1.2.1 hxO
    · rw [hn, hs]; intro hy; exact hO'U (h1.2.2 hy) rfl

end


def Good {X : Type*} (g : ℕ → Set X) (k : ℕ) : Prop :=
  ∀ σ : ℕ → Bool, ∃ x : X, ∀ i < k, (x ∈ g i ↔ σ i = true)

theorem step {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (g : ℕ → Set X) (k : ℕ) (hg : ∀ i < k, IsClopen (g i)) (hG : Good g k)
    (b : Set X) (hb : IsClopen b) :
    ∃ U : Set X, IsClopen U ∧ Good (Function.update g k U) (k + 1) ∧
      ∀ x y : X, (∀ i < k + 1, (x ∈ Function.update g k U i ↔ y ∈ Function.update g k U i)) →
        (x ∈ b ↔ y ∈ b) := by
  let A : (Fin k → Bool) → Set X := fun τ => {x | ∀ i : Fin k, (x ∈ g i ↔ τ i = true)}
  have hAc : ∀ τ, IsClopen (A τ) := by
    intro τ
    have : A τ = ⋂ i : Fin k, {x | x ∈ g i ↔ τ i = true} := by
      ext x; simp [A]
    rw [this]
    refine isClopen_iInter_of_finite fun i => ?_
    cases h : τ i
    · have : {x | x ∈ g i ↔ false = true} = (g i)ᶜ := by ext x; simp
      rw [this]; exact (hg i i.2).compl
    · have : {x | x ∈ g i ↔ true = true} = g i := by ext x; simp
      rw [this]; exact hg i i.2
  have hAne : ∀ τ, (A τ).Nonempty := by
    intro τ
    obtain ⟨x, hx⟩ := hG (fun i => if h : i < k then τ ⟨i, h⟩ else false)
    refine ⟨x, fun i => ?_⟩
    rw [hx i i.2]; simp
  have hAdisj : ∀ τ τ' x, x ∈ A τ → x ∈ A τ' → τ = τ' := by
    intro τ τ' x h h'
    funext i
    have := (h i).symm.trans (h' i)
    simpa using this
  let P : (Fin k → Bool) → Prop := fun τ => (A τ ∩ b).Nonempty ∧ (A τ \ b).Nonempty
  let spl : (Fin k → Bool) → Set X := fun τ =>
    (perfect_split hX (hAc τ) (hAne τ)).choose
  have hspl : ∀ τ, IsClopen (spl τ) ∧ spl τ ⊆ A τ ∧ (spl τ).Nonempty ∧ (A τ \ spl τ).Nonempty :=
    fun τ => (perfect_split hX (hAc τ) (hAne τ)).choose_spec
  let T : (Fin k → Bool) → Set X := fun τ => if P τ then b else spl τ
  have hTc : ∀ τ, IsClopen (T τ) := by
    intro τ; simp only [T]; split_ifs
    · exact hb
    · exact (hspl τ).1
  let U : Set X := ⋃ τ, A τ ∩ T τ
  have hUc : IsClopen U := isClopen_iUnion_of_finite fun τ => (hAc τ).inter (hTc τ)
  have hU : ∀ τ x, x ∈ A τ → (x ∈ U ↔ x ∈ T τ) := by
    intro τ x hx
    constructor
    · intro h
      obtain ⟨τ', hτ'⟩ := Set.mem_iUnion.1 h
      have := hAdisj τ' τ x hτ'.1 hx
      subst this; exact hτ'.2
    · intro h; exact Set.mem_iUnion.2 ⟨τ, hx, h⟩
  have hTboth : ∀ τ, (A τ ∩ T τ).Nonempty ∧ (A τ \ T τ).Nonempty := by
    intro τ
    simp only [T]
    split_ifs with h
    · exact h
    · exact ⟨⟨(hspl τ).2.2.1.some, (hspl τ).2.1 (hspl τ).2.2.1.some_mem, (hspl τ).2.2.1.some_mem⟩,
        (hspl τ).2.2.2⟩
  refine ⟨U, hUc, ?_, ?_⟩
  · intro σ
    let τ : Fin k → Bool := fun i => σ i
    cases hσ : σ k
    · obtain ⟨x, hxA, hxT⟩ := (hTboth τ).2
      refine ⟨x, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [Function.update_of_ne (Nat.ne_of_lt h)]; rw [hxA ⟨i, h⟩]
      · subst h; rw [Function.update_self, hσ]; simp
        exact fun hxU => hxT ((hU τ x hxA).1 hxU)
    · obtain ⟨x, hxA, hxT⟩ := (hTboth τ).1
      refine ⟨x, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [Function.update_of_ne (Nat.ne_of_lt h)]; rw [hxA ⟨i, h⟩]
      · subst h; rw [Function.update_self, hσ]; simp
        exact (hU τ x hxA).2 hxT
  · intro x y hxy
    have hxA : x ∈ A (fun i => decide (x ∈ g i)) := fun i => by simp
    have hyA : y ∈ A (fun i => decide (x ∈ g i)) := fun i => by
      have := hxy i (by omega)
      rw [Function.update_of_ne (by omega)] at this
      simpa using this.symm
    set τ : Fin k → Bool := fun i => decide (x ∈ g i)
    have hxU : x ∈ U ↔ y ∈ U := by
      have := hxy k (by omega)
      simpa using this
    have hT : x ∈ T τ ↔ y ∈ T τ := by rw [← hU τ x hxA, ← hU τ y hyA]; exact hxU
    by_cases hP : P τ
    · simpa [T, hP] using hT
    · simp only [P, not_and_or, Set.not_nonempty_iff_eq_empty] at hP
      rcases hP with h | h
      · constructor
        · intro hxb
          have : x ∈ A τ ∩ b := ⟨hxA, hxb⟩
          rw [h] at this; exact this.elim
        · intro hyb
          have : y ∈ A τ ∩ b := ⟨hyA, hyb⟩
          rw [h] at this; exact this.elim
      · constructor
        · intro _; by_contra hyb
          have : y ∈ A τ \ b := ⟨hyA, hyb⟩
          rw [h] at this; exact this
        · intro _; by_contra hxb
          have : x ∈ A τ \ b := ⟨hxA, hxb⟩
          rw [h] at this; exact this


theorem exists_homeo {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) : Nonempty (X ≃ₜ (ℕ → Bool)) := by
  obtain ⟨b, hbc, hbsep⟩ := sep_family (X := X) inferInstance
  have key : ∀ (g : ℕ → Set X) (k : ℕ), ∃ U : Set X, (∀ i < k, IsClopen (g i)) → Good g k →
      (IsClopen U ∧ Good (Function.update g k U) (k + 1) ∧
      ∀ x y : X, (∀ i < k + 1, (x ∈ Function.update g k U i ↔ y ∈ Function.update g k U i)) →
        (x ∈ b k ↔ y ∈ b k)) := by
    intro g k
    by_cases h : (∀ i < k, IsClopen (g i)) ∧ Good g k
    · obtain ⟨U, hU⟩ := step hX g k h.1 h.2 (b k) (hbc k)
      exact ⟨U, fun _ _ => hU⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nxt hnxt using key
  let F : ℕ → ℕ → Set X := fun k => Nat.rec (fun _ => ∅) (fun k Fk => Function.update Fk k (nxt Fk k)) k
  have hF : ∀ k, F (k + 1) = Function.update (F k) k (nxt (F k) k) := fun k => rfl
  have hinv : ∀ k, (∀ i < k, IsClopen (F k i)) ∧ Good (F k) k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi => absurd hi (by omega), fun σ => ?_⟩
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      obtain ⟨h1, h2, -⟩ := hnxt (F k) k ih.1 ih.2
      rw [hF]
      refine ⟨fun i hi => ?_, h2⟩
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hik]; exact ih.1 i (by omega)
  let U : ℕ → Set X := fun i => F (i + 1) i
  have stab : ∀ k i, i < k → F k i = U i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i = k
      · subst hik; rfl
      · rw [hF, Function.update_of_ne hik]; exact ih i (by omega)
  have hUc : ∀ i, IsClopen (U i) := fun i => (hinv (i + 1)).1 i (by omega)
  have hUG : ∀ k, Good U k := by
    intro k σ
    obtain ⟨x, hx⟩ := (hinv k).2 σ
    exact ⟨x, fun i hi => by rw [← stab k i hi]; exact hx i hi⟩
  have hUsep : ∀ n x y, (∀ i < n + 1, (x ∈ U i ↔ y ∈ U i)) → (x ∈ b n ↔ y ∈ b n) := by
    intro n x y hxy
    obtain ⟨-, -, h3⟩ := hnxt (F n) n (hinv n).1 (hinv n).2
    apply h3
    intro i hi
    rw [← hF, stab (n + 1) i hi]
    exact hxy i hi
  let Φ : X → (ℕ → Bool) := fun x i => decide (x ∈ U i)
  have hΦc : Continuous Φ := by
    refine continuous_pi fun i => continuous_discrete_rng.2 fun c => ?_
    cases c
    · have : (fun x : X => decide (x ∈ U i)) ⁻¹' {false} = (U i)ᶜ := by ext x; simp
      rw [this]; exact (hUc i).compl.isOpen
    · have : (fun x : X => decide (x ∈ U i)) ⁻¹' {true} = U i := by ext x; simp
      rw [this]; exact (hUc i).isOpen
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨n, hx, hy⟩ := hbsep x y hne
    have : ∀ i < n + 1, (x ∈ U i ↔ y ∈ U i) := by
      intro i _
      have := congrFun hxy i
      simpa [Φ] using this
    exact hy ((hUsep n x y this).1 hx)
  have hΦsurj : Function.Surjective Φ := by
    intro σ
    let K : ℕ → Set X := fun k => {x | ∀ i < k, (x ∈ U i ↔ σ i = true)}
    have hKc : ∀ k, IsClosed (K k) := by
      intro k
      have : K k = ⋂ i ∈ Finset.range k, {x | x ∈ U i ↔ σ i = true} := by
        ext x; simp [K]
      rw [this]
      refine isClosed_biInter fun i _ => ?_
      cases h : σ i
      · have : {x | x ∈ U i ↔ false = true} = (U i)ᶜ := by ext x; simp
        rw [this]; exact (hUc i).compl.isClosed
      · have : {x | x ∈ U i ↔ true = true} = U i := by ext x; simp
        rw [this]; exact (hUc i).isClosed
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun k x hx i hi => hx i (by omega)) (fun k => hUG k σ) (hKc 0).isCompact (hKc)
    refine ⟨x, funext fun i => ?_⟩
    have := Set.mem_iInter.1 hx (i + 1) i (by omega)
    simp only [Φ]
    cases h : σ i
    · simp_all
    · simp_all
  let e : X ≃ (ℕ → Bool) := Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hΦc⟩

end MoiseCH

theorem solution (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) :
    Nonempty (X ≃ₜ Y) := by
  haveI : T2Space X := inferInstance
  haveI : T2Space Y := inferInstance
  haveI : SecondCountableTopology X := by
    letI := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  haveI : SecondCountableTopology Y := by
    letI := TopologicalSpace.metrizableSpaceMetric Y
    infer_instance
  obtain ⟨e⟩ := MoiseCH.exists_homeo hX
  obtain ⟨f⟩ := MoiseCH.exists_homeo hY
  exact ⟨e.trans f.symm⟩
