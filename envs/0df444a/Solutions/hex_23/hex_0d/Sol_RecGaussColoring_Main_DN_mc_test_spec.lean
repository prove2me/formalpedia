-- Prove2me | solution 1 for RecGaussColoring.Main.DN.mc_test_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:33:28.965742+00:00
-- url     : https://prove2.me/submissions/6d9d1e02-6a54-41b9-bb0b-84a5d31c2c8e

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma bfs_succ' (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    bfs I W v (i+1) = bfsStep I W (bfs I W v i) :=
  Function.iterate_succ_apply' _ _ _

lemma layer_zero (W : Finset (Fin I.n)) (v : Fin I.n) : layer I W v 0 = {v} := rfl
lemma ball_zero (W : Finset (Fin I.n)) (v : Fin I.n) : ball I W v 0 = {v} := rfl

lemma layer_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    layer I W v (i+1) = nbSetIn I W (layer I W v i) \ ball I W v i := by
  simp only [layer, ball, bfs_succ', bfsStep]

lemma ball_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    ball I W v (i+1) = ball I W v i ∪ layer I W v (i+1) := by
  rw [layer_succ]; simp only [ball, layer, bfs_succ', bfsStep]

lemma layer_sub_ball (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    layer I W v i ⊆ ball I W v i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [ball_succ]; exact Finset.subset_union_right

lemma ball_mono (W : Finset (Fin I.n)) (v : Fin I.n) : Monotone (ball I W v) := by
  apply monotone_nat_of_le_succ
  intro i; rw [ball_succ]; exact Finset.subset_union_left

lemma ball_sub (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (i : ℕ) :
    ball I W v i ⊆ W := by
  induction i with
  | zero => rw [ball_zero]; simpa using hv
  | succ i ih =>
    rw [ball_succ, layer_succ]
    refine Finset.union_subset ih ?_
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1

lemma ball_cover (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n)
    (hx : x ∈ ball I W v i) : ∃ j ≤ i, x ∈ layer I W v j := by
  induction i with
  | zero => exact ⟨0, le_rfl, hx⟩
  | succ i ih =>
    rw [ball_succ] at hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨j, hj, hj'⟩ := ih h; exact ⟨j, by omega, hj'⟩
    · exact ⟨i+1, le_rfl, h⟩

lemma layer_parity (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (i : ℕ) (x : Fin I.n)
    (hx : x ∈ layer I W v i) : (σ x = σ v ↔ i % 2 = 0) := by
  induction i generalizing x with
  | zero =>
    rw [layer_zero, Finset.mem_singleton] at hx; subst hx; simp
  | succ i ih =>
    rw [layer_succ] at hx
    obtain ⟨hxW, y, hy, hyx⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1
    have hyW : y ∈ W := ball_sub W v hv i (layer_sub_ball W v i hy)
    have h1 := hσ y hyW x hxW hyx
    have h2 := ih y hy
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : (i+1) % 2 = 1 := by omega
      rw [this]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all
    · have : (i+1) % 2 = 0 := by omega
      rw [this]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all

lemma layer_empty_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ)
    (h : layer I W v i = ∅) : layer I W v (i+1) = ∅ := by
  rw [layer_succ, h]
  ext x; simp [nbSetIn]

lemma card_ball_ge (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ)
    (h : (layer I W v i).Nonempty) : i + 1 ≤ (ball I W v i).card := by
  induction i with
  | zero => simp [ball_zero]
  | succ i ih =>
    have hi : (layer I W v i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [layer_empty_succ W v i he] at h
      exact Finset.not_nonempty_empty h
    have hd : Disjoint (ball I W v i) (layer I W v (i+1)) := by
      rw [layer_succ]; exact Finset.disjoint_sdiff
    rw [ball_succ, Finset.card_union_of_disjoint hd]
    have := ih hi
    have := h.card_pos
    omega

lemma layer_n_empty (W : Finset (Fin I.n)) (v : Fin I.n) :
    ¬ (layer I W v I.n).Nonempty := by
  intro h
  have h1 := card_ball_ge W v I.n h
  have h2 := Finset.card_le_univ (ball I W v I.n)
  simp only [Fintype.card_fin] at h2
  omega

lemma ball_closed (W : Finset (Fin I.n)) (v : Fin I.n) (x y : Fin I.n)
    (hx : x ∈ ball I W v I.n) (hy : y ∈ W) (hxy : I.G.Adj x y) : y ∈ ball I W v I.n := by
  obtain ⟨j, hj, hxj⟩ := ball_cover W v I.n x hx
  have hjn : j ≠ I.n := by
    rintro rfl; exact layer_n_empty W v ⟨x, hxj⟩
  have hy' : y ∈ ball I W v (j+1) := by
    rw [ball_succ, layer_succ]
    by_cases hb : y ∈ ball I W v j
    · exact Finset.mem_union_left _ hb
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, hb⟩)
      exact Finset.mem_filter.2 ⟨hy, x, hxj, hxy⟩
  exact ball_mono W v (by omega) hy'

lemma mem_evenLayers (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (x : Fin I.n) :
    x ∈ evenLayers I W v ↔ x ∈ ball I W v I.n ∧ σ x = σ v := by
  unfold evenLayers
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨ball_mono W v (by omega) (layer_sub_ball W v i hx), ?_⟩
    exact (layer_parity W v hv σ hσ i x hx).2 hi.2
  · rintro ⟨hx, hσx⟩
    obtain ⟨j, hj, hxj⟩ := ball_cover W v I.n x hx
    refine ⟨j, ?_, hxj⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (layer_parity W v hv σ hσ j x hxj).1 hσx⟩

/-- Invariant of the component-by-component parity colouring. -/
def Inv (W : Finset (Fin I.n)) (R A : Finset (Fin I.n)) : Prop :=
  R ⊆ W ∧ (∀ x ∈ A, x ∉ R) ∧ (∀ x ∈ R, ∀ y ∈ W, I.G.Adj x y → y ∈ R) ∧
    (∀ x ∈ W, x ∉ R → ∀ y ∈ W, y ∉ R → I.G.Adj x y → (x ∈ A ↔ y ∉ A))

lemma inv_step (W : Finset (Fin I.n)) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (R A : Finset (Fin I.n))
    (hI : Inv W R A) (v : Fin I.n) (hv : v ∈ R) :
    Inv W (R \ ball I R v I.n) (A ∪ evenLayers I R v) := by
  obtain ⟨hRW, hAR, hRc, hP⟩ := hI
  have hσR : ∀ x ∈ R, ∀ y ∈ R, I.G.Adj x y → σ x ≠ σ y :=
    fun x hx y hy h => hσ x (hRW hx) y (hRW hy) h
  have hBR : ball I R v I.n ⊆ R := ball_sub R v hv I.n
  have hE : ∀ x, x ∈ evenLayers I R v ↔ x ∈ ball I R v I.n ∧ σ x = σ v :=
    mem_evenLayers R v hv σ hσR
  refine ⟨fun x hx => hRW (Finset.mem_sdiff.1 hx).1, ?_, ?_, ?_⟩
  · intro x hx hx'
    rw [Finset.mem_sdiff] at hx'
    rcases Finset.mem_union.1 hx with h | h
    · exact hAR x h hx'.1
    · exact hx'.2 ((hE x).1 h).1
  · intro x hx y hy hxy
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hRc x hx.1 y hy hxy, fun hyB => hx.2 ?_⟩
    exact ball_closed R v y x hyB hx.1 hxy.symm
  · intro x hx hxR y hy hyR hxy
    rw [Finset.mem_sdiff, not_and, not_not] at hxR hyR
    by_cases hxR0 : x ∈ R
    · have hyR0 : y ∈ R := hRc x hxR0 y hy hxy
      have hxB := hxR hxR0
      have hyB := hyR hyR0
      have hxA : x ∉ A := fun h => hAR x h hxR0
      have hyA : y ∉ A := fun h => hAR y h hyR0
      have hne := hσR x hxR0 y hyR0 hxy
      simp only [Finset.mem_union, hxA, hyA, false_or, hE, hxB, hyB, true_and]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all
    · have hyR0 : y ∉ R := fun h => hxR0 (hRc y h x hx hxy.symm)
      have hxE : x ∉ evenLayers I R v := fun h => hxR0 (hBR ((hE x).1 h).1)
      have hyE : y ∉ evenLayers I R v := fun h => hyR0 (hBR ((hE y).1 h).1)
      simp only [Finset.mem_union, hxE, hyE, or_false]
      exact hP x hx hxR0 y hy hyR0 hxy

lemma inv_aux (W : Finset (Fin I.n)) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (f : ℕ) :
    ∀ R A : Finset (Fin I.n), Inv W R A → R.card ≤ f →
      ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → (x ∈ twoColorAux I f R A ↔ y ∉ twoColorAux I f R A) := by
  induction f with
  | zero =>
    intro R A hI hc x hx y hy hxy
    have hR : R = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hR
    simp only [twoColorAux]
    exact hI.2.2.2 x hx (Finset.notMem_empty x) y hy (Finset.notMem_empty y) hxy
  | succ f ih =>
    intro R A hI hc x hx y hy hxy
    by_cases h : R.Nonempty
    · simp only [twoColorAux, dif_pos h]
      have hv := R.min'_mem h
      refine ih _ _ (inv_step W σ hσ R A hI _ hv) ?_ x hx y hy hxy
      have : R \ ball I R (R.min' h) I.n ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun he => ?_⟩
        have hm : R.min' h ∈ R \ ball I R (R.min' h) I.n := by rw [he]; exact hv
        exact (Finset.mem_sdiff.1 hm).2 (ball_mono R _ (Nat.zero_le I.n) (by rw [ball_zero]; exact Finset.mem_singleton_self _))
      have := Finset.card_lt_card this
      omega
    · simp only [twoColorAux, dif_neg h]
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      exact hI.2.2.2 x hx (Finset.notMem_empty x) y hy (Finset.notMem_empty y) hxy

theorem two_color_none' (I : Graph3) (W : Finset (Fin I.n)) (h : twoColorSide I W = none) :
    ¬ ∃ A : Finset (Fin I.n), Independent I A ∧ Independent I (W \ A) := by
  rintro ⟨A0, hA0, hWA0⟩
  let σ : Fin I.n → Bool := fun x => decide (x ∈ A0)
  have hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y := by
    intro x hx y hy hxy
    by_cases hxA : x ∈ A0 <;> by_cases hyA : y ∈ A0
    · exact absurd hxy (hA0 x hxA y hyA)
    · simp [σ, hxA, hyA]
    · simp [σ, hxA, hyA]
    · exact absurd hxy (hWA0 x (Finset.mem_sdiff.2 ⟨hx, hxA⟩) y (Finset.mem_sdiff.2 ⟨hy, hyA⟩))
  have hI0 : Inv W W ∅ := by
    refine ⟨le_rfl, by simp, fun x _ y hy _ => hy, ?_⟩
    intro x hx hxW; exact absurd hx hxW
  have key := inv_aux W σ hσ (W.card + 1) W ∅ hI0 (by omega)
  have hT1 : Independent I (twoColorSet I W) := by
    intro x hx y hy hxy
    rw [twoColorSet, Finset.mem_inter] at hx hy
    exact ((key x hx.2 y hy.2 hxy).1 hx.1) hy.1
  have hT2 : Independent I (W \ twoColorSet I W) := by
    intro x hx y hy hxy
    rw [Finset.mem_sdiff, twoColorSet, Finset.mem_inter, not_and] at hx hy
    have hxA := fun h => hx.2 h hx.1
    have hyA := fun h => hy.2 h hy.1
    exact hyA (not_not.1 (mt (key x hx.1 y hy.1 hxy).2 hxA))
  unfold twoColorSide at h
  rw [if_pos ⟨hT1, hT2⟩] at h
  cases h

end RecGaussColoring.Main.DN1

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

lemma encSet_decodes {I : Graph3} (X : Finset (Fin I.n)) : DecodesSet I (encSet I X) X := by
  refine ⟨by simp [encSet], fun i => ?_⟩
  simp [encSet, List.getD_eq_getElem?_getD]

lemma fin3_third : ∀ a b c d : Fin 3, a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a = b := by
  decide

lemma twoColorSide_some {I : Graph3} {W A : Finset (Fin I.n)} (h : twoColorSide I W = some A) :
    Independent I A ∧ Independent I (W \ A) ∧ A ⊆ W := by
  unfold twoColorSide at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.1, hc.2, Finset.inter_subset_right⟩

lemma indep_sub {I : Graph3} {A B : Finset (Fin I.n)} (h : Independent I B) (hAB : A ⊆ B) :
    Independent I A := fun i hi j hj => h i (hAB hi) j (hAB hj)

theorem mc_part1 (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) (out : List ℤ)
    (h : mcTest I P X = MCRes.prog out) : IsProgress 1 (P.kk I.n : ℝ) I out := by
  unfold mcTest at h
  by_cases h1 : Independent I X
  · rw [if_neg (not_not.2 h1)] at h
    by_cases h2 : X.Nonempty ∧ (neighbors I X).card ≤ P.kk I.n * X.card
    · rw [if_pos h2] at h
      cases h
      right; left
      refine ⟨encSet I X, X, rfl, encSet_decodes X, h1, h2.1, ?_⟩
      rw [one_mul]; exact_mod_cast h2.2
    · rw [if_neg h2] at h
      revert h
      generalize hT : twoColorSide I (neighbors I X) = T
      intro h
      cases T with
      | none => cases h
      | some A =>
        obtain ⟨hA1, hA2, -⟩ := twoColorSide_some hT
        simp only at h
        generalize hS : (if (neighbors I X \ A).card ≤ A.card then A else neighbors I X \ A) = S
          at h
        have hSi : Independent I S := by
          rw [← hS]; split_ifs
          · exact hA1
          · exact hA2
        split_ifs at h with h3
        cases h
        left
        refine ⟨_, rfl, S, encSet_decodes S, hSi, ?_⟩
        rw [one_mul]; exact_mod_cast h3
  · rw [if_pos h1] at h; cases h

theorem mc_part2 (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) (h : mcTest I P X = MCRes.multi)
    (color : Fin I.n → Fin 3) (hcol : ∀ i j, I.G.Adj i j → color i ≠ color j) :
    ∃ x ∈ X, ∃ y ∈ X, color x ≠ color y := by
  unfold mcTest at h
  by_cases h1 : Independent I X
  · rw [if_neg (not_not.2 h1)] at h
    by_cases h2 : X.Nonempty ∧ (neighbors I X).card ≤ P.kk I.n * X.card
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      revert h
      generalize hT : twoColorSide I (neighbors I X) = T
      intro h
      cases T with
      | some A =>
        simp only at h
        split_ifs at h
      | none =>
        by_contra hall
        push Not at hall
        apply two_color_none' I (neighbors I X) hT
        by_cases hX : X.Nonempty
        · obtain ⟨x0, hx0⟩ := hX
          refine ⟨(neighbors I X).filter (fun y => color y = color x0 + 1), ?_, ?_⟩
          · intro i hi j hj hij
            rw [Finset.mem_filter] at hi hj
            exact hcol i j hij (hi.2.trans hj.2.symm)
          · have hN : ∀ y ∈ neighbors I X, color y ≠ color x0 := by
              intro y hy
              simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              obtain ⟨x, hx, hxy⟩ := hy
              rw [← hall x hx x0 hx0]
              exact (hcol x y hxy).symm
            intro i hi j hj hij
            simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hi hj
            have hc : color x0 ≠ color x0 + 1 := by
              generalize color x0 = c; revert c; decide
            exact hcol i j hij (fin3_third _ _ _ _ (hN i hi.1) (hi.2 hi.1) (hN j hj.1) (hj.2 hj.1) hc)
        · rw [Finset.not_nonempty_iff_eq_empty] at hX
          subst hX
          refine ⟨∅, fun i hi => by simp at hi, fun i hi => ?_⟩
          simp [neighbors] at hi
  · unfold Independent at h1
    push Not at h1
    obtain ⟨i, hi, j, hj, hij⟩ := h1
    exact ⟨i, hi, j, hj, hcol i j hij⟩

theorem mc_part3 (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) (hpsi : P.psi I.n ≤ X.card)
    (h1 : 1 ≤ P.psi I.n) (h2 : 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n) :
    mcTest I P X ≠ MCRes.unknown := by
  intro hu
  unfold mcTest at hu
  by_cases ha : Independent I X
  · rw [if_neg (not_not.2 ha)] at hu
    have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hb : X.Nonempty ∧ (neighbors I X).card ≤ P.kk I.n * X.card
    · rw [if_pos hb] at hu; cases hu
    · rw [if_neg hb] at hu
      have hN : P.kk I.n * X.card + 1 ≤ (neighbors I X).card := by
        have : ¬ (neighbors I X).card ≤ P.kk I.n * X.card := fun h => hb ⟨hXne, h⟩
        omega
      revert hu
      generalize hT : twoColorSide I (neighbors I X) = T
      intro hu
      cases T with
      | none => cases hu
      | some A =>
        obtain ⟨-, -, hAN⟩ := twoColorSide_some hT
        simp only at hu
        generalize hS : (if (neighbors I X \ A).card ≤ A.card then A else neighbors I X \ A) = S
          at hu
        have hcard := Finset.card_sdiff_add_card_eq_card hAN
        have hS2 : (neighbors I X).card ≤ 2 * S.card := by
          rw [← hS]; split_ifs with hh <;> omega
        split_ifs at hu with h3
        set k := P.kk I.n
        have e1 : k * (neighbors I X).card ≤ k * (2 * S.card) := Nat.mul_le_mul_left _ hS2
        have e2 : k * (k * X.card + 1) ≤ k * (neighbors I X).card := Nat.mul_le_mul_left _ hN
        have e3 : k * k * P.psi I.n ≤ k * k * X.card := Nat.mul_le_mul_left _ hpsi
        have h3' : k * S.card + 1 ≤ I.n := by omega
        nlinarith
  · rw [if_pos ha] at hu; cases hu

theorem mc_test_spec' (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) :
    (∀ out, mcTest I P X = MCRes.prog out → IsProgress 1 (P.kk I.n : ℝ) I out) ∧
    (mcTest I P X = MCRes.multi → ∀ color : Fin I.n → Fin 3,
      (∀ i j, I.G.Adj i j → color i ≠ color j) → ∃ x ∈ X, ∃ y ∈ X, color x ≠ color y) ∧
    (P.psi I.n ≤ X.card → 1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n →
      mcTest I P X ≠ MCRes.unknown) :=
  ⟨mc_part1 P I X, mc_part2 P I X, mc_part3 P I X⟩

theorem common_phase_sound' (P : Prm) (I : Graph3) (out : List ℤ)
    (h : commonPhase I P = some out) : IsProgress 1 (P.kk I.n : ℝ) I out := by
  unfold commonPhase at h
  obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v, -, hv⟩ := List.exists_of_findSome?_eq_some hu
  by_cases hc : u < v ∧ P.psi I.n ≤ (nb I u ∩ nb I v).card
  · rw [if_pos hc] at hv
    revert hv
    generalize hM : mcTest I P (nb I u ∩ nb I v) = M
    intro hv
    cases M with
    | prog o => cases hv; exact mc_part1 P I _ _ hM
    | multi =>
      cases hv
      right; right
      refine ⟨u, v, rfl, ne_of_lt hc.1, fun color hcol => ?_⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := mc_part2 P I _ hM color hcol
      simp only [nb, nbIn, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact fin3_third _ _ _ _ (hcol _ _ hx.1) (hcol _ _ hy.1) (hcol _ _ hx.2) (hcol _ _ hy.2) hxy
    | unknown => cases hv
  · rw [if_neg hc] at hv; cases hv

theorem common_phase_none' (P : Prm) (I : Graph3) (h1 : 1 ≤ P.psi I.n)
    (h2 : 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n) (h : commonPhase I P = none) : GlobalOK P I := by
  have key : ∀ a b : Fin I.n, a < b → P.psi I.n ≤ (nb I a ∩ nb I b).card → False := by
    intro a b hab hc
    unfold commonPhase at h
    rw [List.findSome?_eq_none_iff] at h
    have ha := h a (List.mem_finRange a)
    rw [List.findSome?_eq_none_iff] at ha
    have hb := ha b (List.mem_finRange b)
    rw [if_pos ⟨hab, hc⟩] at hb
    revert hb
    generalize hM : mcTest I P (nb I a ∩ nb I b) = M
    intro hb
    cases M with
    | prog o => cases hb
    | multi => cases hb
    | unknown => exact mc_part3 P I _ hc h1 h2 hM
  refine ⟨h1, h2, fun u v huv => ?_⟩
  by_contra hge
  push Not at hge
  rcases lt_or_gt_of_ne huv with hl | hl
  · exact key u v hl hge
  · exact key v u hl (by rw [Finset.inter_comm]; exact hge)

end RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

theorem solution (P : Prm) (I : Graph3) (X : Finset (Fin I.n)) :
    (∀ out, mcTest I P X = MCRes.prog out → IsProgress 1 (P.kk I.n : ℝ) I out) ∧
    (mcTest I P X = MCRes.multi → ∀ color : Fin I.n → Fin 3,
      (∀ i j, I.G.Adj i j → color i ≠ color j) → ∃ x ∈ X, ∃ y ∈ X, color x ≠ color y) ∧
    (P.psi I.n ≤ X.card → 1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n →
      mcTest I P X ≠ MCRes.unknown) :=
  RecGaussColoring.Main.DN1.mc_test_spec' P I X
