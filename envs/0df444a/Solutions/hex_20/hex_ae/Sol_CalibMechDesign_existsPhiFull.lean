-- Prove2me | solution 1 for CalibMechDesign.existsPhiFull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:02:18.300191+00:00
-- url     : https://prove2.me/submissions/e35ce786-265b-4824-b9ba-e337fbb85418

import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

open CalibMechDesign Finset Set MeasureTheory

theorem solution {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) :
    ∃ φ, IsPhiFull M w φ := by
  classical
  have marginal (i : ι) (ω : Ω) (t : Θ i) :
      ∑ θ : (∀ j, Θ j), (if θ i = t then othersProb M i ω θ else 0) = 1 := by
    let g (j : ι) (v : Θ j) : ℝ := if h : j = i then (if h ▸ v = t then 1 else 0) else M.f j ω v
    have prod_eq (θ : ∀ j, Θ j) : ∏ j, g j (θ j) = if θ i = t then othersProb M i ω θ else 0 := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ j ∈ univ.erase i, g j (θ j) = othersProb M i ω θ := by
        apply prod_congr rfl
        intro j hj
        simp [g, (mem_erase.mp hj).1]
      rw [hrest]
      split_ifs <;> simp_all [g]
    simp_rw [← prod_eq]
    have hsum (j) : ∑ v, g j v = 1 := by
      by_cases hj : j = i
      · subst j; simp [g]
      · simpa [g,hj] using (M.f_mem j ω).2
    simpa [hsum] using (prod_univ_sum (fun j => (univ : Finset (Θ j))) g).symm
  let d0 : (∀ i, Θ i) → (∀ i, A i) → ℝ := fun _ a => if a = M.a0 then 1 else 0
  have h0 (ω) : CKICIR M ω d0 := by
    have hd (i : ι) (t : Θ i) (a : A i) : interim M ω d0 i t a = if M.a0 i = a then 1 else 0 := by
      unfold interim
      have aux (θ : ∀ j, Θ j) : (∑ b : (∀ j, A j), if b i = a then d0 θ b else 0) =
          if M.a0 i = a then 1 else 0 := by
        rw [Finset.sum_eq_single M.a0]
        · simp [d0]
        · intro b _ h
          simp [d0,h]
        · simp
      simp_rw [aux]
      by_cases ha : M.a0 i = a
      · simpa [ha] using marginal i ω t
      · simp [ha]
    refine ⟨fun θ => ⟨fun a => by dsimp [d0]; positivity, by simp [d0]⟩, ?_⟩
    intro i t t'
    simp [hd, ite_mul, Finset.sum_ite_eq]
  have hcompact (ω) : IsCompact {d | CKICIR M ω d} := by
    apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : (∀ i, Θ i) => isCompact_stdSimplex ℝ (∀ i, A i))
    · unfold CKICIR
      simp only [setOf_and, setOf_forall]
      apply IsClosed.inter
      · exact isClosed_iInter fun θ => (isClosed_stdSimplex ℝ _).preimage (continuous_apply θ)
      · refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun t' => IsClosed.inter ?_ ?_
        all_goals
          apply isClosed_le
          all_goals
            try unfold interim
            repeat first | apply continuous_finsetSum; intro _ _ | apply Continuous.mul | apply continuous_const | apply Continuous.apply | split_ifs | fun_prop
    · intro d hd θ _
      exact hd.1 θ
  have hopt (ω) : ∃ d, IsCKOptimal M w ω d := by
    have hc : Continuous (ckValue M w ω) := by unfold ckValue; fun_prop
    obtain ⟨d,hd,hm⟩ := (hcompact ω).exists_isMaxOn ⟨d0,h0 ω⟩ hc.continuousOn
    exact ⟨d,hd,fun d' hd' => hm hd'⟩
  choose d hd using hopt
  exact ⟨fun θ ω _ a => d ω θ a, ⟨fun θ ω _ => (hd ω).1.1 θ, fun _ _ _ => measurable_const⟩, fun ω _ => hd ω⟩
