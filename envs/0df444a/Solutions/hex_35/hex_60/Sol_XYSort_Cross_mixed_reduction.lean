-- Prove2me | solution 1 for XYSort.Cross.mixed_reduction
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:57.269364+00:00
-- url     : https://prove2.me/submissions/741cc67c-4297-4496-a686-404dc6679e08

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

-- Solutions.Binning
section
namespace XYSort.Blocks
open Finset
variable {M : ℕ}
/-- Section 5.4. Start at the first listed time and remove all listed gaps
strictly below twice its gap. Repeating on the tail produces successive
nonempty bins. An unlisted time inherits the bin of the last listed time
at or before it, even when its own gap lies far above the bin. -/
theorem binning (A : Finset (Fin M)) (δ : Fin M → ℝ)
    (hmono : Monotone δ) (hpos : ∀ t ∈ A, 0 < δ t) :
    ∃ (N : ℕ) (μ : ℕ → ℝ) (bin : Fin M → ℕ),
      N ≤ A.card ∧
      (∀ i, i+1 < N → 2 * μ i ≤ μ (i+1)) ∧
      (∀ i < N, 0 < μ i) ∧
      Monotone bin ∧
      (∀ t, (∃ j ∈ A, j ≤ t) → bin t < N ∧ μ (bin t) ≤ δ t) ∧
      (∀ t ∈ A, δ t < 2 * μ (bin t)) ∧
      (∀ i < N, ∃ j ∈ A, bin j = i ∧ μ i = δ j ∧ ∀ k ∈ A, bin k = i → j ≤ k) ∧
      (∀ t j, j ∈ A → j ≤ t → (∀ k ∈ A, k ≤ t → k ≤ j) → bin j = bin t) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · let l := A.min' hA
      have hl : l ∈ A := A.min'_mem hA
      have hmin (t) (ht : t ∈ A) : l ≤ t := A.min'_le t ht
      let B := A.filter fun t => 2 * δ l ≤ δ t
      have hB : B ⊂ A := filter_ssubset.mpr
        ⟨l,hl,(lt_mul_of_one_lt_left (hpos l hl) one_lt_two).not_ge⟩
      obtain ⟨N,μ,bin,hN,hd,hμ,hm,hb,hu,hfirst,hlast⟩ :=
        ih B hB (fun t ht => hpos t (hB.1 ht))
      let E := fun t => ∃ j ∈ B, j ≤ t
      have tailMem (t) (ht : t ∈ A) (he : E t) : t ∈ B := by
        obtain ⟨j,hj,hjt⟩ := he
        exact mem_filter.mpr ⟨ht,(mem_filter.mp hj).2.trans (hmono hjt)⟩
      let bin' := fun t => if E t then bin t + 1 else 0
      let μ' : ℕ → ℝ := fun i => Nat.casesOn i (δ l) μ
      refine ⟨N+1,μ',bin',hN.trans_lt (card_lt_card hB),?_,?_,?_,?_,?_,?_,?_⟩
      · rintro (_|i) hi
        · obtain ⟨j,hj,_,he,_⟩ := hfirst 0 (Nat.lt_of_succ_lt_succ hi)
          change 2 * δ l ≤ μ 0
          rw [he]
          exact (mem_filter.mp hj).2
        · exact hd i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) hi
        · exact hpos l hl
        · exact hμ i (Nat.lt_of_succ_lt_succ hi)
      · intro i j hij
        unfold bin'
        by_cases he : E i
        · have he' : E j := by
            obtain ⟨k,hk,hki⟩ := he
            exact ⟨k,hk,hki.trans hij⟩
          rw [if_pos he,if_pos he']
          exact Nat.succ_le_succ (hm hij)
        · rw [if_neg he]
          exact Nat.zero_le _
      · rintro t ⟨j,hj,hjt⟩
        unfold bin'
        by_cases he : E t
        · rw [if_pos he]
          exact ⟨Nat.succ_lt_succ (hb t he).1,(hb t he).2⟩
        · rw [if_neg he]
          exact ⟨Nat.zero_lt_succ _,hmono ((hmin _ hj).trans hjt)⟩
      · intro t ht
        unfold bin'
        by_cases he : E t
        · rw [if_pos he]
          exact hu t (tailMem t ht he)
        · rw [if_neg he]
          exact lt_of_not_ge (fun h => he ⟨t,mem_filter.mpr ⟨ht,h⟩,le_rfl⟩)
      · rintro (_|i) hi
        · have hne : ¬ E l := fun he =>
            (lt_mul_of_one_lt_left (hpos l hl) one_lt_two).not_ge (mem_filter.mp (tailMem l hl he)).2
          exact ⟨l,hl,if_neg hne,rfl,fun k hk _ => hmin k hk⟩
        · obtain ⟨j,hj,he,hej,hjmin⟩ := hfirst i (Nat.lt_of_succ_lt_succ hi)
          have hEj : E j := ⟨j,hj,le_rfl⟩
          refine ⟨j,hB.1 hj,by simp [bin',hEj,he],hej,?_⟩
          intro k hk hk'
          unfold bin' at hk'
          split at hk'
          · next hEk => exact hjmin k (tailMem k hk hEk) (Nat.succ.inj hk')
          · contradiction
      · intro t j hj hjt hjmax
        unfold bin'
        by_cases he : E t
        · have he' : E j := by
            obtain ⟨k,hk,hkt⟩ := he
            exact ⟨k,hk,hjmax k (hB.1 hk) hkt⟩
          rw [if_pos he',if_pos he,hlast t j (tailMem j hj he') hjt
            (fun k hk => hjmax k (hB.1 hk))]
        · have he' : ¬ E j := by
            rintro ⟨k,hk,hkj⟩
            exact he ⟨k,hk,hkj.trans hjt⟩
          rw [if_neg he',if_neg he]
    · refine ⟨0,fun _ => 0,fun _ => 0,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hA,monotone_const]

end XYSort.Blocks
end

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
private theorem greedy_pivots (g : Fin m → Fin q → ℚ) (good : Finset (Fin m)) :
    ∃ P ⊆ good, LinearIndepOn ℚ g ↑P ∧
      ∀ t ∈ good, t ∈ P ↔ g t ∉ Submodule.span ℚ (g '' ↑(P.filter fun j => j < t)) := by
  induction good using Finset.induction_on_max with
  | empty => exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | insert a S later ih =>
    obtain ⟨P,hP,li,greedy⟩ := ih
    have hp : ∀ j ∈ P, j < a := fun j hj => later j (hP hj)
    have eq : P.filter (fun j => j < a) = P := filter_true_of_mem hp
    by_cases h : g a ∈ Submodule.span ℚ (g '' ↑P)
    · refine ⟨P,hP.trans (subset_insert _ _),li,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · rw [eq]
        exact ⟨fun m => (lt_irrefl t (hp t m)).elim, fun no => (no h).elim⟩
      · exact greedy t ht
    · refine ⟨insert a P,insert_subset_insert a hP,?_,?_⟩
      · rw [coe_insert]
        exact li.insert h
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simp [filter_insert,eq,h]
      · have lt := later t ht
        rw [filter_insert,if_neg (not_lt_of_ge lt.le),mem_insert,or_iff_right lt.ne]
        exact greedy t ht

private theorem realize_pivots (g : Fin m → Fin q → ℚ) (P : Finset (Fin m))
    (li : LinearIndepOn ℚ g ↑P) (v : Fin m → ℚ) :
    ∃ u : Fin q → ℚ, ∀ j ∈ P, ∑ i, g j i * u i = v j := by
  change LinearIndependent ℚ (fun j : P => g j) at li
  let b := Basis.span li
  let V : P → ℚ := fun j => v j
  obtain ⟨f,hf⟩ := (b.constr ℚ V).exists_extend
  let e := Pi.basisFun ℚ (Fin q)
  refine ⟨fun i => f (e i),?_⟩
  intro j hj
  have eval := congrArg f (e.sum_repr (g j))
  simp only [e,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] at eval
  refine eval.trans ?_
  have h := LinearMap.congr_fun hf (b ⟨j,hj⟩)
  rw [Basis.constr_basis] at h
  simpa [b,Basis.span_apply,V] using h

/-- Scan rows in increasing order. A dropped row has a representation in
earlier pivots. A retained row represents itself. -/
theorem chronological_pivots (g : Fin m → Fin q → ℚ) (good : Finset (Fin m)) :
    ∃ (P : Finset (Fin m)) (α : Fin m → Fin m → ℚ), PivotBasis g good P α := by
  classical
  obtain ⟨P,hP,li,greedy⟩ := greedy_pivots g good
  have coeff (t : Fin m) (ht : t ∈ good) :
      ∃ c : Fin m → ℚ, ∑ j ∈ P.filter (fun j => j ≤ t), c j • g j = g t := by
    apply (Submodule.mem_span_image_finset_iff_exists_fun' ℚ).mp
    by_cases hp : t ∈ P
    · exact Submodule.subset_span ⟨t,mem_filter.mpr ⟨hp,le_rfl⟩,rfl⟩
    · have h := not_not.mp (mt (greedy t ht).mpr hp)
      refine Submodule.span_mono (Set.image_mono ?_) h
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a,b.le⟩
  choose! c hc using coeff
  let α (t j : Fin m) := if j ∈ P ∧ j ≤ t then c t j else 0
  refine ⟨P,α,hP,li,?_,greedy,?_,?_,realize_pivots g P li⟩
  · simpa [Module.finrank_pi] using li.fintype_card_le_finrank
  · intro t j h
    apply if_neg
    exact fun e => h.elim (fun h' => h' e.1) (fun h' => h'.not_ge e.2)
  · intro t ht
    refine Eq.trans ?_ (hc t ht)
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro j hj
    by_cases h : j ≤ t <;> simp [α,hj,h]

namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- The change of variables works simultaneously for every good row. -/
theorem assignment (h : PivotBasis g good P α) (v : Fin m → ℚ) :
    ∃ u : Fin q → ℚ, ∀ t ∈ good, ∑ i, g t i * u i = ∑ j ∈ P, α t j * v j := by
  obtain ⟨u,hu⟩ := h.realize v
  refine ⟨u,?_⟩
  intro t ht
  have eq (i : Fin q) : g t i = ∑ j ∈ P, α t j * g j i := by
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,hu j hj]

/-- The original real assignment obeys exactly the same change of variables. -/
theorem real_identity (h : PivotBasis g good P α) (u : Fin q → ℝ)
    (t : Fin m) (ht : t ∈ good) :
    ∑ i, (g t i : ℝ) * u i =
      ∑ j ∈ P, (α t j : ℝ) * (∑ i, (g j i : ℝ) * u i) := by
  have eq (i : Fin q) : (g t i : ℝ) = ∑ j ∈ P, (α t j : ℝ) * (g j i : ℝ) := by
    have hr : g t i = ∑ j ∈ P, α t j * g j i := by
      simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
    exact_mod_cast hr
  simp_rw [eq, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

end PivotBasis
end XYSort
end

-- Solutions.Forest
section
namespace XYSort.Forest
open Finset
variable {V I : Type}
variable [DecidableEq V]
variable {s : State V I} {u v x y : V} {c : I → ℤ}
theorem preserve (h : s.name x = s.name y) :
    (join s u v c).name x = (join s u v c).name y ∧
    ∀ i, (join s u v c).pot x i - (join s u v c).pot y i = s.pot x i - s.pot y i := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq,h]
  by_cases hx : s.name x = s.name u
  · have hy := h.symm.trans hx
    simp [join,eq,hx,hy]
  · have hy : s.name y ≠ s.name u := fun he => hx (h.trans he)
    simp [join,eq,hy,h]

theorem joined (s : State V I) (u v : V) (c : I → ℤ) :
    (join s u v c).name u = (join s u v c).name v := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq]
  · simp [join,eq,Ne.symm eq]

theorem cases_join (h : (join s u v c).name x = (join s u v c).name y) :
    s.name x = s.name y ∨
    (s.name u ≠ s.name v ∧ s.name x = s.name u ∧ s.name y = s.name v) ∨
    (s.name u ≠ s.name v ∧ s.name y = s.name u ∧ s.name x = s.name v) := by
  by_cases eq : s.name u = s.name v
  · left; simpa [join,eq] using h
  simp only [join, if_neg eq] at h
  by_cases hx : s.name x = s.name u <;> by_cases hy : s.name y = s.name u
  · exact Or.inl (hx.trans hy.symm)
  · exact Or.inr (Or.inl ⟨eq,hx,by simpa [hx,hy] using h.symm⟩)
  · exact Or.inr (Or.inr ⟨eq,hy,by simpa [hx,hy] using h⟩)
  · exact Or.inl (by simpa [hx,hy] using h)

variable (l r : ℕ → V) (e : ℕ → I → ℤ)
theorem persist {t T : ℕ} (h : t ≤ T)
    (eq : (scan l r e t).name x = (scan l r e t).name y) :
    (scan l r e T).name x = (scan l r e T).name y ∧
    ∀ i, (scan l r e T).pot x i - (scan l r e T).pot y i =
      (scan l r e t).pot x i - (scan l r e t).pot y i := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨eq,fun _ => rfl⟩
  | succ T h ih =>
    obtain ⟨hn,hp⟩ := preserve (u := l T) (v := r T) (c := e T) ih.1
    exact ⟨hn,fun i => (hp i).trans (ih.2 i)⟩

theorem connected_iff (t : ℕ) : Connected l r t x y ↔
    (scan l r e t).name x = (scan l r e t).name y := by
  constructor
  · intro conn
    apply conn
    exact fun k hk => (persist l r e (t := k+1) hk
      (joined (scan l r e k) (l k) (r k) (e k))).1
  · induction t generalizing x y with
    | zero =>
      intro h f _
      exact congrArg f h
    | succ t ih =>
      intro h f hf
      have prev : ∀ k < t, f (l k) = f (r k) := fun k hk => hf k (by omega)
      have edge := hf t (by omega)
      rw [scan] at h
      rcases cases_join h with h|⟨_,h1,h2⟩|⟨_,h1,h2⟩
      · exact ih h f prev
      · exact (ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)
      · exact ((ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)).symm

theorem untouched (i : I) (t : ℕ) (h : ∀ k < t, taken l r e k → e k i = 0) (x : V) :
    (scan l r e t).pot x i = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have old := ih (fun k hk => h k (by omega))
    by_cases eq : (scan l r e t).name (l t) = (scan l r e t).name (r t)
    · simp [scan,join,eq,old]
    · simp [scan,join,eq,old,h t (by omega) eq]

theorem causal {t T : ℕ} (h : t ≤ T) (conn : Connected l r t x y)
    (i : I) (zero : ∀ k < t, taken l r e k → e k i = 0) :
    (scan l r e T).pot x i = (scan l r e T).pot y i := by
  have hp := (persist l r e h ((connected_iff l r e t).mp conn)).2 i
  rw [untouched l r e i t zero,untouched l r e i t zero] at hp
  omega

theorem bridge (ne : s.name u ≠ s.name v) (hu : s.name x = s.name u)
    (hv : s.name y = s.name v) (i : I) :
    (join s u v c).pot x i - (join s u v c).pot y i =
      (s.pot x i - s.pot u i) + c i + (s.pot v i - s.pot y i) := by
  simp only [join, if_neg ne, if_pos hu, if_neg (show s.name y ≠ s.name u from
    fun h => ne (h.symm.trans hv))]
  ring

variable [Fintype I]
omit [DecidableEq V] in
theorem eval_add (w : I → ℝ) (p q : I → ℤ) :
    eval w (p+q) = eval w p + eval w q := by
  simp [eval,add_mul,sum_add_distrib]

omit [DecidableEq V] in
theorem eval_sub (w : I → ℝ) (p q : I → ℤ) :
    eval w (p-q) = eval w p - eval w q := by
  simp [eval,sub_mul,sum_sub_distrib]

theorem exact_diff (w : I → ℝ) (a : V → ℝ) (t : ℕ)
    (labels : ∀ k < t, taken l r e k → eval w (e k) = a (l k) - a (r k))
    (h : (scan l r e t).name x = (scan l r e t).name y) :
    eval w ((scan l r e t).pot x - (scan l r e t).pot y) = a x - a y := by
  induction t generalizing x y with
  | zero =>
    have eq : x = y := h
    simp [eq,eval]
  | succ t ih =>
    let S := scan l r e t
    have old : ∀ {x y}, S.name x = S.name y →
        eval w (S.pot x - S.pot y) = a x - a y :=
      fun h => ih (fun k hk => labels k (by omega)) h
    have changeSide : ∀ {x y}, S.name (l t) ≠ S.name (r t) →
        S.name x = S.name (l t) → S.name y = S.name (r t) →
        eval w ((scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y) = a x - a y := by
      intro x y ne hx hy
      have eq : (scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y =
          (S.pot x - S.pot (l t)) + e t + (S.pot (r t) - S.pot y) :=
        funext (bridge (c := e t) ne hx hy)
      rw [eq,eval_add,eval_add,old hx,old hy.symm,labels t (by omega) ne]
      ring
    rw [scan] at h
    rcases cases_join h with he|⟨ne,hx,hy⟩|⟨ne,hy,hx⟩
    · have eq : (scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y = S.pot x - S.pot y :=
        funext (preserve (u := l t) (v := r t) (c := e t) he).2
      rw [eq,old he]
    · exact changeSide ne hx hy
    · have h' := changeSide ne hy hx
      rw [eval_sub] at h' ⊢
      linarith

omit [Fintype I] in
theorem pair_support (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (h : paired l r opp t x y)
    (i : I) (zero : ∀ k < t, taken l r e k → e k i = 0) :
    (phi (scan l r e T) opp x + phi (scan l r e T) opp y) i = 0 := by
  have h1 := causal l r e ht h.1 i zero
  have h2 := causal l r e ht h.2 i zero
  simp only [phi,Pi.add_apply,Pi.sub_apply]
  omega

theorem pair_value (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (h : paired l r opp t x y) (w : I → ℝ) (a : V → ℝ)
    (ha : ∀ v, a (opp v) = -a v)
    (labels : ∀ k < T, taken l r e k → eval w (e k) = a (l k) - a (r k)) :
    eval w (phi (scan l r e T) opp x + phi (scan l r e T) opp y) = 2 * (a x + a y) := by
  have h1 := exact_diff l r e w a T labels
    (persist l r e ht ((connected_iff l r e t).mp h.1)).1
  have h2 := exact_diff l r e w a T labels
    (persist l r e ht ((connected_iff l r e t).mp h.2)).1
  rw [eval_sub,ha] at h1 h2
  rw [eval_add,phi,phi,eval_sub,eval_sub]
  linarith

/-- Equation (1): integer coefficients use no variable absent from all earlier
kept labels. Evaluation doubles the true gap, independently of the final roots. -/
theorem good_comparison (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (hxy : paired l r opp t x y) (huv : paired l r opp t u v)
    (w : I → ℝ) (a : V → ℝ) (ha : ∀ z, a (opp z) = -a z)
    (labels : ∀ k < T, taken l r e k → eval w (e k) = a (l k) - a (r k)) :
    let Φ := phi (scan l r e T) opp
    let C := Φ x + Φ y + (Φ u + Φ v)
    (∀ i, (∀ k < t, taken l r e k → e k i = 0) → C i = 0) ∧
      eval w C = 2 * (a x + a y + (a u + a v)) := by
  dsimp only
  constructor
  · intro i zero
    rw [Pi.add_apply,pair_support l r e opp ht hxy i zero,pair_support l r e opp ht huv i zero]
    rfl
  · rw [eval_add,pair_value l r e opp ht hxy w a ha labels,
         pair_value l r e opp ht huv w a ha labels]
    ring

end XYSort.Forest
end

-- Solutions.ForestSize
section
namespace XYSort.Forest
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V]
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
omit [Fintype V] in
theorem mem_kept {k t : ℕ} : k ∈ kept l r e t ↔ k < t ∧ taken l r e k := by
  simp only [kept,mem_filter,mem_range,taken]

theorem kept_count (t : ℕ) :
    (kept l r e t).card + (univ.image (scan l r e t).name).card ≤ Fintype.card V := by
  induction t with
  | zero => simp [kept,scan]
  | succ t ih =>
    let S := scan l r e t
    let u := l t
    let v := r t
    let C := univ.image S.name
    let C' := univ.image (join S u v (e t)).name
    by_cases eq : S.name u = S.name v
    · have k : kept l r e (t+1) = kept l r e t := by
        unfold kept
        rw [range_add_one,filter_insert,if_neg (not_not.mpr eq)]
      rw [k,scan]
      have sn : join S u v (e t) = S := if_pos eq
      exact sn.symm ▸ ih
    · have k : (kept l r e (t+1)).card = (kept l r e t).card+1 := by
        have hn : t ∉ kept l r e t := fun h => lt_irrefl t ((mem_kept l r e).mp h).1
        unfold kept at hn ⊢
        rw [range_add_one,filter_insert,if_pos eq,card_insert_of_notMem hn]
      have hu : S.name u ∈ C := mem_image_of_mem _ (mem_univ u)
      have sub : C' ⊆ C.erase (S.name u) := by
        intro z hz
        obtain ⟨w,_,rfl⟩ := mem_image.mp hz
        rw [mem_erase]
        simp only [join,if_neg eq]
        split
        · exact ⟨Ne.symm eq,mem_image_of_mem _ (mem_univ v)⟩
        · exact ⟨by assumption,mem_image_of_mem _ (mem_univ w)⟩
      have lt := card_le_card sub
      rw [card_erase_of_mem hu] at lt
      rw [k]
      change (kept l r e t).card + 1 + C'.card ≤ Fintype.card V
      change (kept l r e t).card + C.card ≤ Fintype.card V at ih
      have pos : 0 < C.card := card_pos.mpr ⟨_,hu⟩
      omega

theorem support_count {α : Type} [DecidableEq α] (used : ℕ → Finset α) (t B : ℕ)
    (h : ∀ k ∈ kept l r e t, (used k).card ≤ B) :
    ((kept l r e t).biUnion used).card ≤ Fintype.card V * B := by
  have hk := kept_count l r e t
  have hle : (kept l r e t).card ≤ Fintype.card V := by omega
  calc
    _ ≤ ∑ k ∈ kept l r e t, (used k).card := card_biUnion_le
    _ ≤ ∑ _ ∈ kept l r e t, B := sum_le_sum h
    _ = (kept l r e t).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hle

variable {S : State V I} {u v x y : V} {c : I → ℤ}
theorem block_grow (S : State V I) (u v x : V) (c : I → ℤ) :
    block S x ⊆ block (join S u v c) x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(preserve (mem_filter.mp hz).2).1⟩

theorem block_add (ne : S.name u ≠ S.name v)
    (hu : S.name x = S.name u) (hv : S.name y = S.name v) :
    (block S x).card + (block S y).card ≤ (block (join S u v c) x).card := by
  have dis : Disjoint (block S x) (block S y) := by
    rw [disjoint_left]
    intro z hzx hzy
    exact ne (hu.symm.trans (((mem_filter.mp hzx).2).symm.trans (((mem_filter.mp hzy).2).trans hv)))
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset (block_grow _ _ _ _ _)
  intro z hz
  have nn := (mem_filter.mp (block_grow S u v y c hz)).2
  exact mem_filter.mpr ⟨mem_univ _,nn.trans ((preserve hv).1.trans
    ((joined S u v c).symm.trans (preserve hu).1.symm))⟩

variable [Fintype I]
theorem mass_add (a b : I → ℤ) : mass (a+b) ≤ mass a + mass b := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem mass_symm (a b : I → ℤ) : mass (a-b) = mass (b-a) := by
  apply sum_congr rfl
  intro i _
  rw [ Pi.sub_apply, Pi.sub_apply, ← Int.natAbs_neg, neg_sub]

/-- A path joining components has two old subpaths and the single new edge. -/
private theorem cross_mass (B : ℕ) (hc : mass c ≤ B)
    (ne : S.name u ≠ S.name v) (hu : S.name x = S.name u)
    (hv : S.name y = S.name v)
    (hx : mass (S.pot x - S.pot u) + B ≤ (block S x).card * B)
    (hy : mass (S.pot y - S.pot v) + B ≤ (block S y).card * B) :
    mass ((join S u v c).pot x - (join S u v c).pot y) + B ≤
      (block (join S u v c) x).card * B := by
  have eq : (join S u v c).pot x - (join S u v c).pot y =
      (S.pot x - S.pot u) + c + (S.pot v - S.pot y) := funext (bridge ne hu hv)
  rw [eq]
  apply le_trans _ (Nat.mul_le_mul_right B (block_add ne hu hv))
  rw [Nat.add_mul]
  have h1 := mass_add (S.pot x - S.pot u) c
  have h2 := mass_add (S.pot x - S.pot u + c) (S.pot v - S.pot y)
  rw [mass_symm (S.pot v) _] at h2
  omega

theorem path_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (h : (scan l r e t).name x = (scan l r e t).name y) :
    mass ((scan l r e t).pot x - (scan l r e t).pot y) + B ≤
      (block (scan l r e t) x).card * B := by
  induction t generalizing x y with
  | zero =>
    have pos : 0 < (block (scan l r e 0) x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    simpa [scan,mass] using Nat.le_mul_of_pos_left B pos
  | succ t ih =>
    let S := scan l r e t
    have old : ∀ {x y}, S.name x = S.name y →
        mass (S.pot x - S.pot y) + B ≤ (block S x).card * B := by
      intro x y hxy
      apply ih _ hxy
      intro k hk
      rw [mem_kept] at hk
      exact hc k ((mem_kept l r e).mpr ⟨by omega,hk.2⟩)
    have edge : S.name (l t) ≠ S.name (r t) → mass (e t) ≤ B :=
      fun ne => hc t ((mem_kept l r e).mpr ⟨by omega,ne⟩)
    rw [scan] at h ⊢
    rcases cases_join h with ho|⟨ne,hx,hy⟩|⟨ne,hy,hx⟩
    · have eq : (join S (l t) (r t) (e t)).pot x - (join S (l t) (r t) (e t)).pot y =
          S.pot x - S.pot y := funext (preserve ho).2
      change mass ((join S (l t) (r t) (e t)).pot x - (join S (l t) (r t) (e t)).pot y)
        + B ≤ _
      rw [eq]
      exact (old ho).trans (Nat.mul_le_mul_right B (card_le_card (block_grow _ _ _ _ _)))
    · exact cross_mass B (edge ne) ne hx hy (old hx) (old hy)
    · have beq : block (join S (l t) (r t) (e t)) x = block (join S (l t) (r t) (e t)) y := by
        change (join S (l t) (r t) (e t)).name x = (join S (l t) (r t) (e t)).name y at h
        unfold block
        rw [h]
      rw [mass_symm]
      exact (cross_mass B (edge ne) ne hy hx (old hy) (old hx)).trans
        (Nat.mul_le_mul_right _ (le_of_eq (congrArg card beq.symm)))

theorem diff_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (h : Connected l r t x y) :
    mass ((scan l r e t).pot x - (scan l r e t).pot y) ≤ Fintype.card V * B := by
  have bound := path_mass l r e hc ((connected_iff l r e t).mp h)
  exact (Nat.le_add_right _ B).trans (bound.trans
    (Nat.mul_le_mul_right B (card_le_univ _)))

theorem pair_mass {t T B : ℕ} (opp : V → V) (ht : t ≤ T)
    (hc : ∀ k ∈ kept l r e T, mass (e k) ≤ B) (h : paired l r opp t x y) :
    mass (phi (scan l r e T) opp x + phi (scan l r e T) opp y) ≤ 2 * Fintype.card V * B := by
  let S := scan l r e T
  have up (p q : V) (hc : Connected l r t p q) : Connected l r T p q :=
    fun f hf => hc f fun k hk => hf k (by omega)
  have eq : phi S opp x + phi S opp y =
      (S.pot x - S.pot (opp y)) + (S.pot y - S.pot (opp x)) := by
    funext i
    simp only [phi, Pi.add_apply, Pi.sub_apply]
    ring
  change mass (phi S opp x + phi S opp y) ≤ _
  rw [eq,Nat.mul_assoc,two_mul]
  exact (mass_add _ _).trans (Nat.add_le_add
    (diff_mass l r e hc (up _ _ h.1)) (diff_mass l r e hc (up _ _ h.2)))

theorem good_mass {t T B : ℕ} (opp : V → V) (ht : t ≤ T)
    (hc : ∀ k ∈ kept l r e T, mass (e k) ≤ B)
    (hxy : paired l r opp t x y) (huv : paired l r opp t u v) :
    let Φ := phi (scan l r e T) opp
    mass (Φ x + Φ y + (Φ u + Φ v)) ≤ 4 * Fintype.card V * B := by
  intro Φ
  have hx := pair_mass l r e opp ht hc hxy
  have hu := pair_mass l r e opp ht hc huv
  exact (mass_add _ _).trans ((Nat.add_le_add hx hu).trans (le_of_eq (by ring)))

end XYSort.Forest
end

-- Solutions.PivotGram
section
namespace XYSort.PivotBasis
open Finset
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {m q n : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
theorem euclid_inner (x y : Fin q → ℚ) :
    ⟪euclid q x, euclid q y⟫ = ((∑ i, x i * y i : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,euclid,mul_comm]

/-- Rational dual vectors provided by the pivot system also separate
the real rows, hence linear independence survives the field extension. -/
theorem real_independent (h : PivotBasis g good P α) :
    LinearIndependent ℝ (fun i : P => euclid q (g i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨u,hu⟩ := h.realize (fun i => if i = j.val then 1 else 0)
  have dual (i : P) : ⟪euclid q (g i), euclid q u⟫ = if i = j then 1 else 0 := by
    rw [euclid_inner,hu i i.property]
    by_cases he : i = j <;> simp [he]
  have h0 := congrArg (fun x => ⟪x, euclid q u⟫) hc
  simpa [sum_inner,real_inner_smul_left,dual,mul_ite] using h0

theorem euclid_integral {x y : Fin q → ℚ} {z w : Fin q → ℤ}
    (hx : ∀ i, x i = (z i : ℚ)) (hy : ∀ i, y i = (w i : ℚ)) :
    ∃ t : ℤ, ⟪euclid q x, euclid q y⟫ = (t : ℝ) := by
  refine ⟨∑ i, z i * w i, ?_⟩
  rw [euclid_inner]
  simp [hx,hy]

theorem euclid_norm {x : Fin q → ℚ} {z : Fin q → ℤ} (hx : ∀ i, x i = (z i : ℚ)) :
    ‖euclid q x‖ ≤ (Forest.mass z : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)).trans ?_
  have eq : (∑ i, ‖(euclid q x).ofLp i‖) = (Forest.mass z : ℝ) := by
    unfold Forest.mass
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    change ‖(x i : ℝ)‖ = ((z i).natAbs : ℝ)
    rw [hx,Real.norm_eq_abs,Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [eq]

/-- The full-dimensional Euclidean rows satisfy all three hypotheses
of the Gram determinant and weight argument in Section 5.3. -/
theorem euclid_data (h : PivotBasis g good P α) (hn : 0 < n)
    (hg : ∀ t ∈ good, ∃ z : Fin q → ℤ, (∀ i, g t i = (z i : ℚ)) ∧ Forest.mass z ≤ n^4) :
    (∀ i ∈ good, ‖euclid q (g i)‖ ≤ (n:ℝ)^5) ∧
    LinearIndependent ℝ (fun j : P => euclid q (g j)) ∧
    (∀ i j : P, ∃ z : ℤ, ⟪euclid q (g i), euclid q (g j)⟫ = (z:ℝ)) := by
  let f := fun i : P => euclid q (g i)
  have hint (i j : P) : ∃ t : ℤ, ⟪f i,f j⟫ = (t : ℝ) := by
    obtain ⟨z,hz,_⟩ := hg _ (h.subset i.property)
    obtain ⟨w,hw,_⟩ := hg _ (h.subset j.property)
    exact euclid_integral hz hw
  have hnorm (i : Fin m) (hi : i ∈ good) : ‖euclid q (g i)‖ ≤ (n:ℝ)^5 := by
    obtain ⟨z,hz,hm⟩ := hg i hi
    refine (euclid_norm hz).trans ?_
    exact_mod_cast hm.trans (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5))
  exact ⟨hnorm,h.real_independent,hint⟩

end XYSort.PivotBasis
end

-- Solutions.OrderCount
section
namespace XYSort
open Finset
variable {n : ℕ}
def IsSumRank (r : Cell n → ℕ) : Prop :=
  Function.Injective r ∧ (∀ p, r p < n^2) ∧
    ∃ A B : Fin n → ℤ, ∀ p q : Cell n, r p < r q ↔
      val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

end XYSort
end

-- Solutions.AllRanks
section
namespace XYSort
open Finset
noncomputable def allRanks (n : ℕ) : Finset (Cell n → ℕ) := by
  classical
  exact (univ.image fun r : Cell n → Fin (n^2) => fun p => (r p).val).filter IsSumRank

variable {n : ℕ}
@[simp] theorem mem_allRanks {r : Cell n → ℕ} : r ∈ allRanks n ↔ IsSumRank r := by
  classical
  unfold allRanks
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨fun p => ⟨r p,h.2.1 p⟩,mem_univ _,rfl⟩,h⟩⟩

private theorem mem_predecessors (A B : Fin n → ℤ) (p q : Cell n) :
    p ∈ predecessors A B q ↔ before A B p q := by
  classical
  simp [predecessors]

private theorem before_total (A B : Fin n → ℤ) (p q : Cell n) (h : p ≠ q) :
    before A B p q ∨ before A B q p := by
  have hh : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact h (Prod.ext he.1 he.2)
  unfold before
  omega

private theorem sumRank_lt (A B : Fin n → ℤ) (p q : Cell n) (h : before A B p q) :
    sumRank A B p < sumRank A B q := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [mem_predecessors] at hx ⊢
    unfold before at *
    omega
  · intro hsub
    have hself := (mem_predecessors A B p p).mp (hsub ((mem_predecessors A B p q).mpr h))
    unfold before at hself
    omega

theorem sumRank_lt_iff (A B : Fin n → ℤ) (p q : Cell n) :
    sumRank A B p < sumRank A B q ↔ val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  refine ⟨fun h => ?_,sumRank_lt A B p q⟩
  have hne : p ≠ q := ne_of_apply_ne (sumRank A B) h.ne
  exact (before_total A B p q hne).resolve_right fun h' => h.asymm (sumRank_lt A B q p h')

theorem sumRank_mem (A B : Fin n → ℤ) : sumRank A B ∈ allRanks n := by
  apply mem_allRanks.mpr
  refine ⟨?_,?_,A,B,sumRank_lt_iff A B⟩
  · intro p q he
    by_contra hne
    rcases before_total A B p q hne with h | h
    · exact (sumRank_lt A B p q h).ne he
    · exact (sumRank_lt A B q p h).ne he.symm
  · intro p
    have h : predecessors A B p ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have hself := (mem_predecessors A B p p).mp (hs (mem_univ p))
      unfold before at hself
      omega
    simpa [sumRank,Cell,Fintype.card_prod,pow_two] using card_lt_card h

end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.Weights
section
namespace XYSort
open Finset
private theorem one_weight {ρ U : ℝ} (hp : 0 < ρ) (hu : ρ ≤ U) :
    ∃ w : ℕ, 4*U ≤ ρ*2^w ∧ ρ*2^w ≤ 8*U ∧
      ∀ j < w, ρ*2^j < 4*U := by
  have ex : ∃ w : ℕ, 4*U ≤ ρ*2^w := by
    obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (4*U/ρ) (by norm_num : (1:ℝ) < 2)
    rw [mul_comm] at hw
    exact ⟨w,by rw [mul_comm ρ,mul_comm 4]; exact (div_lt_iff₀ hp).mp hw |>.le⟩
  let w := Nat.find ex
  have min : ∀ j < w, ρ*2^j < 4*U := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  refine ⟨w,Nat.find_spec ex,?_,min⟩
  cases h : w with
  | zero => simp only [pow_zero,mul_one]; linarith
  | succ j =>
    rw [pow_succ]
    rw [h] at min
    linarith [min j (Nat.lt_succ_self _)]

theorem weight_budget {ι : Type*} [Fintype ι] (ρ : ι → ℝ) {U : ℝ}
    (hp : ∀ i, 0 < ρ i) (hu : ∀ i, ρ i ≤ U) (hdet : 1 ≤ ∏ i, ρ i) :
    ∃ w : ι → ℕ, (∀ i, 4*U ≤ ρ i*2^(w i) ∧ ∀ j < w i, ρ i*2^j < 4*U) ∧
        (2:ℝ)^(∑ i, w i) ≤ (8*U)^Fintype.card ι := by
  choose w hw using fun i => one_weight (hp i) (hu i)
  refine ⟨w,fun i => ⟨(hw i).1,(hw i).2.2⟩,?_⟩
  calc
    _ ≤ (∏ i, ρ i) * 2^(∑ i, w i) := le_mul_of_one_le_left (by positivity) hdet
    _ = ∏ i, ρ i * 2^(w i) := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    _ ≤ ∏ _ : ι, (8*U) := prod_le_prod (fun i _ => mul_nonneg (hp i).le (by positivity))
        (fun i _ => (hw i).2.1)
    _ = _ := by rw [prod_const,card_univ]

theorem weight_count {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℕ)
    (hw : (2:ℝ)^(∑ i, w i) ≤ (8*(n:ℝ)^5)^Fintype.card ι) :
    (∑ i, w i) ≤ Fintype.card ι * (5*ell n + 3) := by
  have he : (n:ℝ) ≤ 2^ell n := by
    exact_mod_cast ((show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _))
  apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
  apply hw.trans
  rw [mul_comm (Fintype.card ι),pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_add,mul_comm 5,pow_mul]
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) he 5]

end XYSort
end

-- Solutions.GramWeights
section
namespace XYSort
open Finset Matrix InnerProductSpace
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x ", " y "⟫" => inner ℝ x y
private theorem gs_diag (f : ι → E) (i : ι) :
    ⟪gramSchmidt ℝ f i, f i⟫ = ‖gramSchmidt ℝ f i‖^2 := by
  rw [gramSchmidt_def'' ℝ f i,inner_add_right,real_inner_self_eq_norm_sq,inner_sum]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro j hj
  rw [inner_smul_right,gramSchmidt_orthogonal ℝ f (mem_Iio.mp hj).ne',mul_zero]

/-- Factor the Gram matrix into a unit lower triangular matrix and an
upper triangular matrix whose diagonal consists of squared residual norms. -/
theorem gram_det_product (f : ι → E) :
    (gram ℝ f).det = (∏ i, ‖gramSchmidt ℝ f i‖)^2 := by
  let G := gramSchmidt ℝ f
  let B : Matrix ι ι ℝ := Matrix.of fun i j => ⟪G i, f j⟫
  let c := fun i j => ⟪G j, f i⟫ / ‖G j‖^2
  let A : Matrix ι ι ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + (if j < i then c i j else 0)
  have ha : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [A,hij.ne,hij.not_gt]
  have hb : B.IsUpperTriangular := by
    intro i j hij
    exact gramSchmidt_inv_triangular ℝ f (show j < i from hij)
  have factor : gram ℝ f = A * B := by
    ext i j
    rw [gram_apply,mul_apply]
    have eq := congrArg (fun v => ⟪v, f j⟫) (gramSchmidt_def'' ℝ f i)
    rw [inner_add_left,sum_inner] at eq
    simp_rw [real_inner_smul_left] at eq
    rw [eq]
    have flt : univ.filter (fun k => k < i) = Finset.Iio i := by ext; simp
    simp only [A,of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,if_true,← sum_filter,flt]
    rfl
  rw [factor,det_mul,det_of_isLowerTriangular A ha,det_of_isUpperTriangular hb]
  have diag : ∀ i, B i i = ‖G i‖^2 := gs_diag f
  have unit : ∀ i, A i i = 1 := by simp [A]
  simp_rw [diag,unit,prod_const_one,one_mul,prod_pow]
  rfl

theorem gs_distance (f : ι → E) (hf : LinearIndependent ℝ f) (i : ι)
    (y : E) (hy : y ∈ Submodule.span ℝ (f '' Set.Iio i)) :
    ‖gramSchmidt ℝ f i‖ ≤ ‖f i - y‖ := by
  have orth : ⟪gramSchmidt ℝ f i, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact gramSchmidt_inv_triangular ℝ f hj
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right,hx,hz,add_zero]
    | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]
  have h := real_inner_le_norm (gramSchmidt ℝ f i) (f i - y)
  rw [inner_sub_right,orth,sub_zero,gs_diag,pow_two] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (gramSchmidt_ne_zero i hf))

theorem gs_product_lower (f : ι → E) (hf : LinearIndependent ℝ f)
    (hint : ∀ i j, ∃ z : ℤ, ⟪f i, f j⟫ = (z : ℝ)) :
    1 ≤ ∏ i, ‖gramSchmidt ℝ f i‖ := by
  choose z hz using hint
  let Z : Matrix ι ι ℤ := Matrix.of z
  have eq : (Z.det : ℝ) = (gram ℝ f).det := by
    have m : (Int.castRingHom ℝ).mapMatrix Z = gram ℝ f := by
      ext i j
      exact (hz i j).symm
    exact ((Int.castRingHom ℝ).map_det Z).trans (congrArg Matrix.det m)
  have pos : 0 < (Z.det : ℝ) := by
    rw [eq]
    exact (posDef_gram_of_linearIndependent hf).det_pos
  have hz' : 1 ≤ Z.det := by exact_mod_cast (show (0:ℝ) < Z.det from pos)
  have bound : (1:ℝ) ≤ (gram ℝ f).det := eq ▸ (by exact_mod_cast hz' : (1:ℝ) ≤ Z.det)
  rw [gram_det_product] at bound
  have nonneg : 0 ≤ ∏ i, ‖gramSchmidt ℝ f i‖ := prod_nonneg (fun i _ => norm_nonneg _)
  nlinarith

theorem gram_weights {n : ℕ} (f : ι → E) (hf : LinearIndependent ℝ f)
    (hint : ∀ i j, ∃ z : ℤ, ⟪f i, f j⟫ = (z : ℝ)) (hu : ∀ i, ‖f i‖ ≤ (n:ℝ)^5) :
    ∃ w : ι → ℕ, (∀ i, ∀ y ∈ Submodule.span ℝ (f '' Set.Iio i),
      4*(n:ℝ)^5 ≤ ‖f i - y‖*2^(w i)) ∧
      (∑ i, w i) ≤ Fintype.card ι * (5*ell n + 3) := by
  let ρ := fun i => ‖gramSchmidt ℝ f i‖
  have hp : ∀ i, 0 < ρ i := fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i hf)
  have hle : ∀ i, ρ i ≤ (n:ℝ)^5 := by
    intro i
    have h := gs_distance f hf i 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans (hu i)
  obtain ⟨w,hw,sum⟩ := weight_budget ρ hp hle (gs_product_lower f hf hint)
  exact ⟨w,fun i y hy => (hw i).1.trans
    (mul_le_mul_of_nonneg_right (gs_distance f hf i y hy) (by positivity)),weight_count w sum⟩

end XYSort
end

-- Solutions.CoeffBound
section
namespace XYSort.CoeffBound
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Prefix sums are the residual vectors in the reverse scan of Claim 5.2. -/
noncomputable def partialRow (P : ℕ → E) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range i, a j • P j

/-- The distance of the new pivot from the old span lower bounds the
norm of any combination with a specified coefficient at this pivot. -/
theorem project (P : ℕ → E) (a : ℕ → ℝ) {ρ : ℝ} {i : ℕ}
    (hρ : ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ ≤ ‖P i - y‖) :
    |a i| * ρ ≤ ‖partialRow P a (i+1)‖ := by
  by_cases ha : a i = 0
  · simp [ha]
  let S := Submodule.span ℝ (P '' Set.Iio i)
  have hy : partialRow P a i ∈ S := by
    apply S.sum_mem
    intro j hj
    apply S.smul_mem
    apply Submodule.subset_span
    exact Set.mem_image_of_mem P (show j ∈ Set.Iio i from mem_range.mp hj)
  have hh := hρ _ (S.neg_mem (S.smul_mem (a i)⁻¹ hy))
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg (a i))).trans
  rw [← Real.norm_eq_abs,← norm_smul,sub_neg_eq_add,smul_add,smul_inv_smul₀ ha,add_comm]
  simp only [partialRow,sum_range_succ,le_refl]

/-- One subtraction bounds both the coefficient times the row length
budget and the length of the new residual. -/
theorem reverse_step (P : ℕ → E) (a : ℕ → ℝ) {ρ U : ℝ} {w i : ℕ}
    (hu : 0 < U) (hp : ‖P i‖ ≤ U)
    (hρ : ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ ≤ ‖P i - y‖)
    (hw : 4 * U ≤ ρ * 2^w) :
    |a i| * U ≤ ‖partialRow P a (i+1)‖ * 2^w ∧
     ‖partialRow P a i‖ ≤ ‖partialRow P a (i+1)‖ * 2^w := by
  have hr : ρ ≤ U := by
    have h := hρ 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans hp
  have pow : (4 : ℝ) ≤ 2^w := by
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [mul_comm ((2 : ℝ)^_) U]
    exact hw.trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have coeff : 4 * (|a i| * U) ≤ ‖partialRow P a (i+1)‖ * 2^w := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg (a i))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (project P a hρ) (by positivity))
  have haux := mul_le_mul_of_nonneg_left pow (norm_nonneg (partialRow P a (i+1)))
  constructor
  · linarith only [coeff,haux,norm_nonneg (partialRow P a (i+1))]
  · have htri : ‖partialRow P a i‖ ≤ ‖partialRow P a (i+1)‖ + |a i| * U := by
      calc
        _ = ‖partialRow P a (i+1) - a i • P i‖ := by
          simp [partialRow,sum_range_succ]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl
          (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
    linarith only [htri,coeff,haux,norm_nonneg (partialRow P a (i+1))]

/-- Claim 5.2, indexed from zero. No weight before j enters the bound. -/
theorem coefficient_bound (P : ℕ → E) (a ρ : ℕ → ℝ) (w : ℕ → ℕ) {r j : ℕ} {U : ℝ}
    (hu : 0 < U) (hp : ∀ i < r, ‖P i‖ ≤ U)
    (hρ : ∀ i < r, ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ i ≤ ‖P i - y‖)
    (hw : ∀ i < r, 4 * U ≤ ρ i * 2^(w i))
    (hrow : ‖∑ i ∈ range r, a i • P i‖ ≤ U) (hj : j < r) :
    |a j| ≤ 2^(∑ i ∈ Ico j r, w i) := by
  have extend (i : ℕ) (hi : i < r)
      (h : ‖partialRow P a (i+1)‖ ≤ U * 2^(∑ k ∈ Ico (i+1) r, w k)) :
      ‖partialRow P a (i+1)‖ * 2^(w i) ≤ U * 2^(∑ k ∈ Ico i r, w k) := by
    have eq : Ico i r = insert i (Ico (i+1) r) := by
      ext x
      simp only [mem_Ico,mem_insert]
      omega
    rw [eq,sum_insert (by simp),add_comm (w i),pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hr : ‖partialRow P a (j+1)‖ ≤ U * 2^(∑ k ∈ Ico (j+1) r, w k) := by
    apply Nat.decreasingInduction' (P := fun i =>
        ‖partialRow P a i‖ ≤ U * 2^(∑ k ∈ Ico i r, w k)) _ hj
    · simpa [partialRow] using hrow
    intro i hi _ ih
    exact (reverse_step P a hu (hp i hi) (hρ i hi) (hw i hi)).2.trans (extend i hi ih)
  apply (mul_le_mul_iff_left₀ hu).mp
  rw [mul_comm ((2 : ℝ)^_) U]
  exact (reverse_step P a hu (hp j hj) (hρ j hj) (hw j hj)).1.trans (extend j hj hr)

end XYSort.CoeffBound
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem binReverse_step {i N : ℕ} (W : ℕ → ℕ) (hi : i < N) :
    binReverse N W i = binReverse N W (i+1) + 4 * W i - 1 := by
  unfold binReverse
  rw [show N-i = N-(i+1)+1 by omega, binScan, show N-1-(N-(i+1)) = i by omega]

theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

/-- Track weight and number of nonzero counter states across an interval
in each direction. A nonzero output costs one subtraction. -/
private theorem scan_interval {N a b : ℕ} (W : ℕ → ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    let S := 4 * ∑ i ∈ Ico a b, W i
    binScan W a + S ≤ binScan W b + (b-a) ∧
    binReverse N W b + S ≤ binReverse N W a + (b-a) ∧
    binScan W b + (∑ i ∈ Ico a b, if 0 < binScan W (i+1) then 1 else 0) ≤
      binScan W a + S ∧
    binReverse N W a + (∑ i ∈ Ico a b, if 0 < binReverse N W i then 1 else 0) ≤
      binReverse N W b + S := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    have e := binReverse_step W hb
    simp only [sum_Ico_succ_top hi]
    have f : binScan W (i+1) = binScan W i + 4 * W i - 1 := by rw [binScan]
    split_ifs <;> exact ⟨by omega,by omega,by omega,by omega⟩

/-- Every allowed cut obeys (4) for all intervals crossing the cut. -/
theorem allowedCuts_bound {N : ℕ} {W : ℕ → ℕ} {a b c : ℕ}
    (hc : c ∈ allowedCuts N W) (ha : a ≤ c) (hb : c < b) (hN : b < N) :
    4 * (∑ i ∈ Icc a b, W i) ≤ b-a+1 := by
  obtain ⟨_,hf,hr⟩ := mem_allowedCuts.mp hc
  have hfwd := (scan_interval (N := N) W (show a ≤ c+1 by omega) (by omega)).1
  have hbwd := (scan_interval (N := N) W (show c+1 ≤ b+1 by omega) hN).2.1
  rw [← Ico_add_one_right_eq_Icc, ← sum_Ico_consecutive W
    (show a ≤ c+1 by omega) (show c+1 ≤ b+1 by omega)]
  omega

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
theorem discarded_separation {rows : Finset ι} {bin : ι → ℕ} {cuts : Finset ℕ} {t : ι}
    (ht : t ∈ rows) (hkeep : t ∉ discarded rows bin cuts J) {a : ℕ}
    (earlier : ∃ c ∈ cuts, a ≤ c ∧ c < bin t) : J < bin t - a := by
  obtain ⟨c,hc,ha,hb⟩ := earlier
  by_contra! he
  exact hkeep (mem_filter.mpr ⟨ht,c,hc,hb,by omega⟩)

/-- A row in bin b can only be lost to a cut at b-1, ..., b-J.
Overlapping discard intervals and forbidden cuts only improve the bound. -/
theorem lost_residues_le (allowed : Finset ℕ) (H J b : ℕ) :
    ((range H).filter fun r => ∃ c ∈ cutResidue allowed H r, c < b ∧ b - c ≤ J).card ≤ J := by
  have h : ((range H).filter fun r => ∃ c ∈ cutResidue allowed H r, c < b ∧ b - c ≤ J)
      ⊆ (range J).image (fun i => (b - 1 - i) % H) := by
    intro r hr
    obtain ⟨_,c,hc,hb,hJ⟩ := mem_filter.mp hr
    refine mem_image.mpr ⟨b - 1 - c,mem_range.mpr (by omega),?_⟩
    rw [show b - 1 - (b - 1 - c) = c by omega]
    exact (mem_filter.mp hc).2
  exact (card_le_card h).trans (card_image_le.trans (le_of_eq (card_range J)))

theorem total_discarded (rows : Finset ι) (bin : ι → ℕ) (allowed : Finset ℕ) (H J : ℕ) :
    (∑ r ∈ range H, (discarded rows bin (cutResidue allowed H r) J).card) ≤ rows.card * J := by
  simp only [discarded,card_filter]
  rw [sum_comm,← sum_const_nat (s := rows) (m := J) (f := fun _ => J) (fun _ _ => rfl)]
  apply sum_le_sum
  intro t _
  simpa only [card_filter] using lost_residues_le allowed H J (bin t)

/-- Section 5.4. A minimum-loss residue satisfies the average-loss bound.
Each kept comparison is separated from every earlier block. -/
theorem residue_bound (rows : Finset ι) (bin : ι → ℕ) (allowed : Finset ℕ)
    {H J : ℕ} (hH : 0 < H) :
    ∃ r < H, let cuts := cutResidue allowed H r
             let lost := discarded rows bin cuts J
             lost.card ≤ rows.card * J / H ∧
             ∀ t ∈ rows, t ∉ lost → ∀ a c, c ∈ cuts → a ≤ c → c < bin t → J ≤ bin t - a := by
  let loss := fun r => (discarded rows bin (cutResidue allowed H r) J).card
  obtain ⟨r,hr,hmin⟩ := (range H).exists_min_image loss ⟨0,mem_range.mpr hH⟩
  refine ⟨r,mem_range.mp hr,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hH).mpr
    calc
      loss r * H = ∑ _ ∈ range H, loss r := by simp [Nat.mul_comm]
      _ ≤ ∑ s ∈ range H, loss s := sum_le_sum hmin
      _ ≤ _ := total_discarded rows bin allowed H J
  · exact fun t ht hk a c hc ha hb => (discarded_separation ht hk ⟨c,hc,ha,hb⟩).le

end XYSort
end

-- Solutions.Gaps
section
namespace XYSort
open Finset
variable {m : ℕ}
private lemma gap_cover (d : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) (w : ℝ)
    (hw : 0 ≤ w) (hd : ∀ i ∈ S, ∀ j ∈ S, d i - d j ≤ w) :
    ∃ R : Finset (Fin m), R ⊆ S ∧ R.card ≤ 2^k ∧
      ∀ i ∈ S, ∃ j ∈ R, 0 ≤ d i - d j ∧ d i - d j ≤ w / 2^k := by
  induction k generalizing S w with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨j,hj,hmin⟩ := S.exists_min_image d h
      refine ⟨{j}, singleton_subset_iff.mpr hj, by simp, ?_⟩
      exact fun i hi => ⟨j, mem_singleton_self _, sub_nonneg.mpr (hmin i hi), by simpa using hd i hi j hj⟩
    · exact ⟨∅, empty_subset _, by simp, fun i hi => (h ⟨i,hi⟩).elim⟩
  | succ k ih =>
    by_cases h : S.Nonempty
    · obtain ⟨l,hl,hmin⟩ := S.exists_min_image d h
      obtain ⟨u,hu,hmax⟩ := S.exists_max_image d h
      let L := S.filter fun i => d i + d i ≤ d l + d u
      let U := S.filter fun i => ¬ d i + d i ≤ d l + d u
      have width := hd u hu l hl
      have lw : ∀ i ∈ L, ∀ j ∈ L, d i - d j ≤ w/2 := by
        intro i hi j hj
        linarith only [(mem_filter.mp hi).2, hmin j (mem_filter.mp hj).1, width]
      have uw : ∀ i ∈ U, ∀ j ∈ U, d i - d j ≤ w/2 := by
        intro i hi j hj
        linarith only [(mem_filter.mp hj).2, hmax i (mem_filter.mp hi).1, width]
      obtain ⟨P,hP,hPc,hPl⟩ := ih L (w/2) (by positivity) lw
      obtain ⟨Q,hQ,hQc,hQu⟩ := ih U (w/2) (by positivity) uw
      refine ⟨P ∪ Q, union_subset (hP.trans (filter_subset _ _)) (hQ.trans (filter_subset _ _)), ?_, ?_⟩
      · have := card_union_le P Q
        rw [pow_succ]
        omega
      · intro i hi
        rw [pow_succ', ← div_div]
        by_cases hli : d i + d i ≤ d l + d u
        · obtain ⟨j,hj,hb⟩ := hPl i (mem_filter.mpr ⟨hi,hli⟩)
          exact ⟨j,mem_union_left _ hj,hb⟩
        · obtain ⟨j,hj,hb⟩ := hQu i (mem_filter.mpr ⟨hi,hli⟩)
          exact ⟨j,mem_union_right _ hj,hb⟩
    · exact ⟨∅, empty_subset _, by simp, fun i hi => (h ⟨i,hi⟩).elim⟩

private lemma gap_rounds (k a : ℕ) (ha : 0 < a) (d : Fin m → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hd : ∀ i j, d i - d j ≤ w) :
    ∃ rep : ℕ → Fin m → Fin m,
      (∀ t < a, (univ.image (rep t)).card ≤ min m (2^k)) ∧
      ∀ i, 0 ≤ residual d rep a i ∧ residual d rep a i ≤ w / (2^k)^a := by
  induction a generalizing d w with
  | zero => omega
  | succ a ih =>
    obtain ⟨R,_,hR,hcov⟩ := gap_cover d k univ w hw (fun i _ j _ => hd i j)
    choose f hf using fun i => hcov i (mem_univ _)
    have fc : (univ.image f).card ≤ min m (2^k) := by
      refine le_min (by simpa using (card_le_univ (univ.image f))) (le_trans (card_le_card ?_) hR)
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (hf i).1
    by_cases hz : a = 0
    · subst a
      refine ⟨fun _ => f, fun _ _ => fc, fun i => ?_⟩
      simpa [residual] using (hf i).2
    let e := fun i => d i - d (f i)
    have he : ∀ i j, e i - e j ≤ w/2^k := by
      intro i j
      exact (sub_le_self _ (hf j).2.1).trans (hf i).2.2
    obtain ⟨g,hg,he'⟩ := ih (by omega) e (w/2^k) (by positivity) he
    let rep : ℕ → Fin m → Fin m := fun t => Nat.casesOn t f g
    have hs (t : ℕ) : residual d rep (t+1) = residual e g t := by
      induction t with
      | zero => rfl
      | succ t ht =>
        rw [residual, ht]
        rfl
    refine ⟨rep, ?_, fun i => ?_⟩
    · rintro (_|t) ht
      · exact fc
      · exact hg t (Nat.lt_of_succ_lt_succ ht)
    · rw [hs, pow_succ', ← div_div]
      exact he' i

private lemma residual_sum (d : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (i : Fin m) (a : ℕ) :
    d i - ∑ t ∈ range a, residual d rep t (rep t i) = residual d rep a i := by
  induction a with
  | zero => simp [residual]
  | succ a ih => rw [sum_range_succ, ← sub_sub, ih, residual]

theorem gaps {m n k a : ℕ} (hn : 0 < n) (ha : 0 < a) (hk : n^5 ≤ (2^k)^a)
    (μ : ℝ) (hμ : 0 < μ) (d : Fin m → ℝ) (hd : ∀ i, μ ≤ d i ∧ d i < 2 * μ) :
    ∃ rep : ℕ → Fin m → Fin m,
      (∀ t < a, (Finset.univ.image (rep t)).card ≤ min m (2^k)) ∧
      ∀ i, 0 ≤ d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ∧
        d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ≤ μ / (n : ℝ)^5 := by
  obtain ⟨rep, hc, hr⟩ := gap_rounds k a ha d μ hμ.le (fun i j => by
    linarith only [(hd i).2,(hd j).1])
  refine ⟨rep,hc,fun i => ?_⟩
  rw [residual_sum]
  refine ⟨(hr i).1, (hr i).2.trans (div_le_div_of_nonneg_left hμ.le (by positivity) ?_)⟩
  exact_mod_cast hk

end XYSort
end

-- Solutions.GapStability
section
namespace XYSort.Forest
open Finset
variable {I : Type} [Fintype I]
theorem eval_weight_sub (u d : I → ℝ) (c : I → ℤ) :
    eval (u-d) c = eval u c - eval d c := by simp [eval,mul_sub,sum_sub_distrib]

theorem eval_le_mass {u : I → ℝ} {c : I → ℤ} {B : ℝ}
    (h : ∀ i, c i ≠ 0 → |u i| ≤ B) :
    |eval u c| ≤ (mass c : ℝ) * B := by
  unfold mass eval
  rw [Nat.cast_sum,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (h _ hi) (Nat.cast_nonneg _)

/-- Equation (2) and stability under relative n⁻⁵ error. Coordinates may
represent both the shared variables u (dᵢ = 0) and the gaps (uᵢ = 0). -/
theorem gap_stability_scalar {n : ℕ} (hn : 0 < n) {c : I → ℤ} {b : ℝ} {d D : I → ℝ}
    {g : ℝ} (hg : 0 < g) (hm : mass c ≤ n^4) (he : b + eval d c = 2*g)
    (hd : ∀ i, c i ≠ 0 → 0 ≤ d i ∧ d i ≤ g)
    (hD : ∀ i, c i ≠ 0 → |d i - D i| ≤ d i / (n:ℝ)^5) :
    |b| ≤ (2+(n:ℝ)^4)*g ∧
    |b + eval D c - 2*g| ≤ g/n ∧ g ≤ b + eval D c := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (mass c : ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast hm
  have h1 : |eval d c| ≤ (n:ℝ)^4 * g := by
    apply le_trans (eval_le_mass _) (mul_le_mul_of_nonneg_right hm' hg.le)
    intro i hi
    exact (abs_of_nonneg (hd i hi).1).le.trans (hd i hi).2
  have h2 : |eval (d-D) c| ≤ g/n := by
    have hb : ∀ i, c i ≠ 0 → |(d-D) i| ≤ g/(n:ℝ)^5 := by
      intro i hi
      exact (hD i hi).trans (div_le_div_of_nonneg_right (hd i hi).2 (by positivity))
    calc
      _ ≤ (mass c : ℝ) * (g/(n:ℝ)^5) := eval_le_mass hb
      _ ≤ (n:ℝ)^4 * (g/(n:ℝ)^5) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by field_simp
  rw [eval_weight_sub] at h2
  have eq : b + eval D c - 2*g = eval D c - eval d c := by linarith only [he]
  rw [eq,abs_sub_comm]
  refine ⟨?_,h2,?_⟩
  · rw [abs_le] at h1 ⊢
    constructor <;> linarith only [he,h1.1,h1.2,hg]
  · linarith only [he,(abs_le.mp h2).2,div_le_self hg.le hn']

end XYSort.Forest
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
/-- All cuts under consideration are sufficiently far from this row and satisfy (4). -/
def safeRow (C : Finset ℕ) (W : ℕ → ℕ) (ℓ b : ℕ) : Prop :=
  ∀ a, (∃ c ∈ C, a ≤ c ∧ c < b) →
    100 * ℓ ≤ b - a ∧ 4 * (∑ i ∈ Icc a b, W i) ≤ b - a + 1

theorem bin_growth {μ : ℕ → ℝ} {a b : ℕ}
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hab : a ≤ b) :
    (2:ℝ)^(b-a) * μ a ≤ μ b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show b + 1 - a = b - a + 1 by omega, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun i hi => doubling i (by omega)))
      (by norm_num : (0:ℝ) ≤ 2)).trans (doubling b (by omega))

/-- Integer exponents suffice. The factor lost to coefficients, the original
variable, and the n^50 target together uses at most 1 + 59ℓ + w bits. -/
theorem loss_exponents {n ℓ w L : ℕ}
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ) (hJ : 100 * ℓ ≤ L) (hw : 4 * w ≤ L + 1) :
    2 * (n:ℝ)^59 * 2^w ≤ (2:ℝ)^L := by
  have hpos : 0 < ℓ := Nat.pos_of_ne_zero (by
    intro he
    rw [he, pow_zero] at hℓ
    omega)
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  calc
    _ ≤ 2 * ((2:ℝ)^ℓ)^59 * 2^w := by gcongr
    _ = (2:ℝ)^(1 + ℓ * 59 + w) := by rw [pow_add, pow_add, pow_one, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The contribution of a single omitted variable in (3), including its coefficient. -/
theorem omitted_term {μ : ℕ → ℝ} {n ℓ a b w : ℕ} {g α x : ℝ}
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ)
    (hJ : 100 * ℓ ≤ b - a) (hw : 4 * w ≤ b - a + 1) (hab : a ≤ b)
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hμ : 0 < μ a) (hg : μ b ≤ g)
    (hα : |α| ≤ (n:ℝ)^4 * 2^w) (hx : |x| ≤ 2 * (n:ℝ)^5 * μ a) :
    |α * x| ≤ g / (n:ℝ)^50 := by
  have hn' : 0 < n := by omega
  rw [abs_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n:ℝ)^4 * 2^w) * (2 * (n:ℝ)^5 * μ a) * (n:ℝ)^50 := by gcongr
    _ = 2 * (n:ℝ)^59 * 2^w * μ a := by ring
    _ ≤ (2:ℝ)^(b-a) * μ a :=
      mul_le_mul_of_nonneg_right (loss_exponents hn hℓ hJ hw) hμ.le
    _ ≤ g := (bin_growth doubling hab).trans hg

variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
/-- Bound the sum of omitted terms for either family of variables. -/
theorem omitted_sum
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ) (hs : safeRow C W ℓ b)
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hμ : ∀ i ≤ b, 0 < μ i)
    (hbg : μ b ≤ g)
    (bin : P → ℕ) (α x : P → ℝ)
    (ha : ∀ j, α j ≠ 0 → bin j ≤ b)
    (hα : ∀ j, α j ≠ 0 → |α j| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (bin j) b, W i))
    (hx : ∀ j, α j ≠ 0 → |x j| ≤ 2 * (n:ℝ)^5 * μ (bin j)) :
    (∑ j with ¬localBin C b (bin j), α j * x j) ≤
      Fintype.card P * (g / (n:ℝ)^50) := by
  have hg := (hμ b le_rfl).trans_le hbg
  calc
    _ ≤ ∑ _j ∈ univ.filter (fun j => ¬localBin C b (bin j)), g / (n:ℝ)^50 := by
      apply sum_le_sum
      intro j hj
      by_cases hj' : α j = 0
      · rw [hj',zero_mul]
        positivity
      have hab := ha j hj'
      have hcut : ∃ c ∈ C, bin j ≤ c ∧ c < b := by
        by_contra h
        exact (mem_filter.mp hj).2 ⟨hab,h⟩
      obtain ⟨hJ,hw⟩ := hs _ hcut
      exact (le_abs_self _).trans
        (omitted_term hn hℓ hJ hw hab doubling (hμ _ hab) hbg (hα j hj') (hx j hj'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem kept_safe {T : Type} {H r N : ℕ} {rows : Finset T} {bin : T → ℕ} {t : T}
    (ht : t ∈ rows) (hb : bin t < N)
    (hkeep : t ∉ discarded rows bin (cutResidue (allowedCuts N W) H r) (100 * ℓ)) :
    safeRow (cutResidue (allowedCuts N W) H r) W ℓ (bin t) := by
  intro a ha
  refine ⟨(discarded_separation ht hkeep ha).le,?_⟩
  obtain ⟨c,hc,hac,hcb⟩ := ha
  exact allowedCuts_bound (mem_filter.mp hc).1 hac hcb hb

theorem pivot_size (hn : 2 ≤ n) {d v ν : ℝ} (hν : 0 < ν)
    (hd : d < 2 * ν) (hv : |v| ≤ (2+(n:ℝ)^4)*d) :
    |v| ≤ 2 * (n:ℝ)^5 * ν := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hfour : (2:ℝ) ≤ (n:ℝ)^4 :=
    h.trans (by simpa using pow_le_pow_right₀ (a := (n:ℝ)) (by linarith) (show 1 ≤ 4 by decide))
  have hfive : 2 + (n:ℝ)^4 ≤ (n:ℝ)^5 := by
    rw [pow_succ]
    linarith only [hfour, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)^4)]
  calc
    _ ≤ _ := hv
    _ ≤ (n:ℝ)^5 * (2 * ν) :=
      (mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ 2+(n:ℝ)^4)).trans
        (mul_le_mul_of_nonneg_right hfive (by positivity))
    _ = _ := by ring

/-- Claim 5.3, one row. The row has gap g, pivot times in bins p and gap times
in bins s. The bound on the number of variables is weaker than the O(n)
bound supplied by the forests. -/
theorem feasible_row (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (hs : safeRow C W ℓ b) (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1))
    (hμ : ∀ i ≤ b, 0 < μ i) (hbg : μ b ≤ g)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ)
    (v : P → ℝ) (d D : G → ℝ)
    (hp : ∀ j, α j ≠ 0 → p j ≤ b)
    (hα : ∀ j, α j ≠ 0 → |α j| ≤ 2^(∑ i ∈ Icc (p j) b, W i))
    (hv : ∀ j, α j ≠ 0 → |v j| ≤ 2 * (n:ℝ)^5 * μ (p j))
    (hc : Forest.mass c ≤ n^4)
    (hd : ∀ i, c i ≠ 0 → s i ≤ b ∧ μ (s i) ≤ d i ∧ d i < 2 * μ (s i) ∧ d i ≤ g)
    (hD : ∀ i, c i ≠ 0 → |d i - D i| ≤ d i / (n:ℝ)^5)
    (he : (∑ j, α j * v j) + Forest.eval d c = 2*g) :
    0 < blockForm C b p s α c v D := by
  let D' : G → ℝ := fun i => if localBin C b (s i) then D i else d i
  have hn' : 0 < n := by omega
  have hpw (k : ℕ) : (1:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.one_le_pow k n hn'
  have hg := (hμ b le_rfl).trans_le hbg
  have hd0 (i) (hi : c i ≠ 0) := (hμ _ (hd i hi).1).le.trans (hd i hi).2.1
  have lower : g ≤ (∑ j, α j * v j) + Forest.eval D' c := by
    refine (Forest.gap_stability_scalar hn' hg hc he
      (fun i hi => ⟨hd0 i hi,(hd i hi).2.2.2⟩) ?_).2.2
    intro i hi
    dsimp [D']
    split
    · exact hD i hi
    · rw [sub_self,abs_zero]
      exact div_nonneg (hd0 i hi) (by positivity)
  have A : (∑ j with ¬localBin C b (p j), α j * v j) ≤
      Fintype.card P * (g / (n:ℝ)^50) := by
    refine omitted_sum hn hℓ hs doubling hμ hbg p α v hp ?_ hv
    intro j hj
    exact (hα j hj).trans (le_mul_of_one_le_left (by positivity) (hpw 4))
  have B : (∑ i with ¬localBin C b (s i), (c i : ℝ) * d i) ≤
      Fintype.card G * (g / (n:ℝ)^50) := by
    refine omitted_sum hn hℓ hs doubling hμ hbg s (fun i => c i) d ?_ ?_ ?_
    · intro i hi
      exact (hd i (by exact_mod_cast hi)).1
    · intro i _
      have hci : (c i).natAbs ≤ n^4 :=
        (single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact le_trans (by exact_mod_cast hci : ((c i).natAbs:ℝ) ≤ (n:ℝ)^4)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    · intro i hi
      have hi' : c i ≠ 0 := by exact_mod_cast hi
      rw [abs_of_nonneg (hd0 i hi')]
      exact (hd i hi').2.2.1.le.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (hpw 5)) (hμ _ (hd i hi').1).le)
  have htotal : Fintype.card P * (g / (n:ℝ)^50) + Fintype.card G * (g / (n:ℝ)^50) < g := by
    rw [← add_mul]
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < g / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have splitD : Forest.eval D' c =
      (∑ i with localBin C b (s i), (c i : ℝ) * D i) +
      ∑ i with ¬localBin C b (s i), (c i : ℝ) * d i := by
    unfold Forest.eval
    simp only [D', mul_ite]
    exact sum_ite _ _
  rw [splitD, ← sum_filter_add_sum_filter_not univ (fun j => localBin C b (p j))
    (fun j => α j * v j)] at lower
  unfold blockForm
  linarith only [A,B,lower,htotal]

theorem sum_binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (B : Finset ℕ) :
    ∑ i ∈ B, binWeight S p w i = ∑ j ∈ S with p j ∈ B, w j := by
  simp only [binWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

/-- The same bridge for pivots indexed by their original comparison times. -/
theorem coefficient_by_time {ι : Type} [LinearOrder ι] {S : Finset ι}
    {p w : ι → ℕ} {α : ι → ℝ} {t : ι}
    (hmono : Monotone p)
    (hα : ∀ j ∈ S.filter (· ≤ t),
      |α j| ≤ 2 ^ (∑ i ∈ S.filter (fun i => j ≤ i ∧ i ≤ t), w i))
    (j : ι) (hj : j ∈ S.filter (· ≤ t)) :
    |α j| ≤ 2^(∑ i ∈ Icc (p j) (p t), binWeight S p w i) := by
  rw [sum_binWeight]
  refine (hα _ hj).trans (pow_le_pow_right₀ (by norm_num) (sum_le_sum_of_subset ?_))
  intro i hi
  obtain ⟨hi,hji,hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, mem_Icc.mpr ⟨hmono hji, hmono hit⟩⟩

/-- Claim 5.3 for the whole system. Choose the cuts with the loss guarantee
of Section 5.4. The witnesses v and z for the strict inequalities are shared
across all retained rows and use only local variables in each block. -/
theorem claim53 {T : Type} {N H k a : ℕ}
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ) (hH : 0 < H) (ha : 0 < a)
    (hk : n^5 ≤ (2^k)^a)
    (rows : Finset T) (bin : T → ℕ) (g : T → ℝ)
    (m : Fin N → ℕ) (d : Listed m → ℝ)
    (p : P → ℕ) (u v : P → ℝ)
    (α : T → P → ℝ) (c : T → Listed m → ℤ)
    (hcount : Fintype.card P + Fintype.card (Listed m) < n^50)
    (doubling : ∀ i, i+1 < N → 2 * μ i ≤ μ (i+1))
    (hμ : ∀ i < N, 0 < μ i)
    (hbin : ∀ t ∈ rows, bin t < N ∧ μ (bin t) ≤ g t)
    (hd : ∀ i, μ (gapBin i) ≤ d i ∧ d i < 2 * μ (gapBin i))
    (hu : ∀ j, u j < 2 * μ (p j))
    (hv : ∀ j, |v j| ≤ (2+(n:ℝ)^4) * u j)
    (hp : ∀ t ∈ rows, ∀ j, α t j ≠ 0 → p j ≤ bin t)
    (hα : ∀ t ∈ rows, ∀ j, α t j ≠ 0 → |α t j| ≤ 2^(∑ i ∈ Icc (p j) (bin t), W i))
    (hc : ∀ t ∈ rows, Forest.mass (c t) ≤ n^4)
    (hcausal : ∀ t ∈ rows, ∀ i, c t i ≠ 0 → gapBin i ≤ bin t ∧ d i ≤ g t)
    (he : ∀ t ∈ rows, (∑ j, α t j * v j) + Forest.eval d (c t) = 2*g t) :
    ∃ (rep : ∀ i, ℕ → Fin (m i) → Fin (m i)) (z : ∀ i, ℕ → Fin (m i) → ℝ),
      (∀ i, ∀ r < a, (univ.image (rep i r)).card ≤ min (m i) (2^k)) ∧
      ∃ r < H, let cuts := cutResidue (allowedCuts N W) H r
               let lost := discarded rows bin cuts (100 * ℓ)
               lost.card ≤ rows.card * (100 * ℓ) / H ∧
               ∀ t ∈ rows, t ∉ lost →
                 0 < blockForm cuts (bin t) p gapBin (α t) (c t) v (represented rep a z) := by
  have hn' : 0 < n := by omega
  let localD := fun (i : Fin N) (j : Fin (m i)) => d ⟨i,j⟩
  choose rep hrep herr using fun (i : Fin N) =>
    gaps hn' ha hk (μ i) (hμ _ i.isLt) (localD i) (fun j => hd ⟨i,j⟩)
  let z := fun i => residual (localD i) (rep i)
  obtain ⟨r,hr,loss,_⟩ := residue_bound (J := 100 * ℓ) rows bin (allowedCuts N W) hH
  refine ⟨rep,z,hrep,r,hr,loss,?_⟩
  intro t ht hkeep
  obtain ⟨hb,hbg⟩ := hbin t ht
  refine feasible_row hn hℓ hcount (kept_safe ht hb hkeep)
    (fun i hi => doubling i (by omega)) (fun i hi => hμ _ (hi.trans_lt hb))
    hbg p gapBin (α t) (c t) v d _ (hp t ht) (hα t ht) ?_ (hc t ht) ?_ ?_ (he t ht)
  · intro j hj
    exact pivot_size hn (hμ _ ((hp t ht j hj).trans_lt hb)) (hu j) (hv j)
  · intro i hi
    have := hcausal t ht i hi
    exact ⟨this.1, (hd i).1, (hd i).2, this.2⟩
  · rintro ⟨i,j⟩ _
    obtain ⟨hl,hu'⟩ := herr i j
    change |localD i j - ∑ t ∈ range a, residual (localD i) (rep i) t (rep i t j)| ≤ _
    rw [abs_of_nonneg hl]
    exact hu'.trans (div_le_div_of_nonneg_right (hd ⟨i,j⟩).1 (by positivity))

end Blocks
end XYSort
end

-- Solutions.PivotBound
section
namespace XYSort
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Apply the reverse scan in chronological order to an arbitrary finite
set of pivot times. Gaps in the pivot schedule need no placeholder weights. -/
theorem CoeffBound.ordered_bound {T : Type*} [LinearOrder T] (S : Finset T)
    (v : T → E) (a ρ : T → ℝ) (w : T → ℕ) {U : ℝ} (hu : 0 < U)
    (hp : ∀ i ∈ S, ‖v i‖ ≤ U)
    (hρ : ∀ i ∈ S, ∀ y ∈ Submodule.span ℝ (v '' ↑(S.filter (· < i))), ρ i ≤ ‖v i - y‖)
    (hw : ∀ i ∈ S, 4 * U ≤ ρ i * 2^(w i))
    (hrow : ‖∑ i ∈ S, a i • v i‖ ≤ U) {j : T} (hj : j ∈ S) :
    |a j| ≤ 2^(∑ i ∈ S.filter (j ≤ ·), w i) := by
  let e := S.orderEmbOfFin rfl
  let f (x : ℕ) := if h : x < S.card then e ⟨x,h⟩ else j
  have fe (i : Fin S.card) : f i.val = e i := dif_pos i.isLt
  have mem (i : ℕ) (hi : i < S.card) : f i ∈ S := by
    rw [fe ⟨i,hi⟩]
    exact orderEmbOfFin_mem S rfl _
  have surj (i : T) (hi : i ∈ S) : ∃ x : Fin S.card, e x = i := by
    change i ∈ Set.range e
    rwa [range_orderEmbOfFin]
  have lt {x y : ℕ} (hx : x < S.card) (hy : y < S.card) : f x < f y ↔ x < y := by
    rw [fe ⟨x,hx⟩,fe ⟨y,hy⟩,OrderEmbedding.lt_iff_lt]
    rfl
  have inj (x y : ℕ) (hx : x < S.card) (hy : y < S.card) (eq : f x = f y) : x = y := by
    rw [fe ⟨x,hx⟩,fe ⟨y,hy⟩] at eq
    exact congrArg Fin.val (e.injective eq)
  obtain ⟨k,hk⟩ := surj j hj
  have kj := (fe k).trans hk
  have row : ‖∑ i ∈ range S.card, a (f i) • v (f i)‖ ≤ U := by
    apply le_trans (b := ‖∑ i ∈ S, a i • v i‖) _ hrow
    apply le_of_eq
    congr 1
    refine sum_bij (fun i _ => f i) (fun i hi => mem i (mem_range.mp hi))
      (fun i hi u hu => inj i u (mem_range.mp hi) (mem_range.mp hu)) ?_ (fun _ _ => rfl)
    intro b hb
    obtain ⟨x,hx⟩ := surj b hb
    exact ⟨x.val,mem_range.mpr x.isLt,(fe x).trans hx⟩
  have dist (i : ℕ) (hi : i < S.card) :
      ∀ y ∈ Submodule.span ℝ ((v ∘ f) '' Set.Iio i), ρ (f i) ≤ ‖v (f i) - y‖ := by
    intro y hy
    refine hρ _ (mem i hi) y (Submodule.span_mono ?_ hy)
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x < S.card := lt_trans hx hi
    exact ⟨f x,mem_filter.mpr ⟨mem x hx',(lt hx' hi).mpr hx⟩,rfl⟩
  have weight : (∑ i ∈ Ico k.val S.card, w (f i)) = ∑ i ∈ S.filter (j ≤ ·), w i := by
    refine sum_bij (fun i _ => f i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      rw [← kj]
      exact mem_filter.mpr ⟨mem i h2,le_of_not_gt (mt (lt h2 k.isLt).mp (not_lt.mpr h1))⟩
    · intro i hi u hu
      exact inj i u (mem_Ico.mp hi).2 (mem_Ico.mp hu).2
    · intro b hb
      obtain ⟨h1,h2⟩ := mem_filter.mp hb
      obtain ⟨x,hx⟩ := surj b h1
      have fx := (fe x).trans hx
      refine ⟨x.val,mem_Ico.mpr ⟨?_,x.isLt⟩,fx⟩
      rw [← kj,← fx] at h2
      exact le_of_not_gt (mt (lt x.isLt k.isLt).mpr (not_lt.mpr h2))
  have hb := coefficient_bound (v ∘ f) (a ∘ f) (ρ ∘ f) (w ∘ f) hu
    (fun i hi => hp _ (mem i hi)) dist (fun i hi => hw _ (mem i hi)) row k.isLt
  simpa only [Function.comp_apply,kj,weight] using hb

namespace PivotBasis
variable {m q : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
/-- Claim 5.2 for the chronological basis. L may restrict to chosen columns
and then embed rational rows into the real normed space. -/
theorem coefficient_bound (h : PivotBasis g good P α) (L : (Fin q → ℚ) →+ E)
    (ρ : Fin m → ℝ) (w : Fin m → ℕ) {U : ℝ} (hu : 0 < U)
    (hp : ∀ i ∈ P, ‖L (g i)‖ ≤ U)
    (hρ : ∀ i ∈ P, ∀ y ∈ Submodule.span ℝ ((L ∘ g) '' ↑(P.filter (· < i))),
       ρ i ≤ ‖L (g i) - y‖)
    (hw : ∀ i ∈ P, 4 * U ≤ ρ i * 2^(w i))
    {t : Fin m} (ht : t ∈ good) (hrow : ‖L (g t)‖ ≤ U) :
    ∀ j ∈ P.filter (· ≤ t), |(α t j : ℝ)| ≤
      2 ^ (∑ i ∈ P.filter (fun i => j ≤ i ∧ i ≤ t), w i) := by
  let S := P.filter (· ≤ t)
  have sub : S ⊆ P := filter_subset _ _
  have row : (∑ i ∈ S, (α t i : ℝ) • L (g i)) = L (g t) := by
    rw [sum_subset sub (by
      intro i hi ni
      have hlt : t < i := lt_of_not_ge (fun e => ni (mem_filter.mpr ⟨hi,e⟩))
      rw [h.causal t i (Or.inr hlt),Rat.cast_zero,zero_smul])]
    have eq := congrArg L (h.expansion t ht)
    rw [map_sum] at eq
    apply Eq.trans _ eq
    apply sum_congr rfl
    intro i _
    simpa using (map_ratCast_smul L ℚ ℝ (α t i) (g i)).symm
  have dist (i : Fin m) (hi : i ∈ S) :
      ∀ y ∈ Submodule.span ℝ ((L ∘ g) '' ↑(S.filter (· < i))), ρ i ≤ ‖L (g i) - y‖ := by
    intro y hy
    refine hρ i (sub hi) y (Submodule.span_mono (Set.image_mono ?_) hy)
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨sub a,b⟩
  intro j hj
  have hb := CoeffBound.ordered_bound S (L ∘ g) (fun i => (α t i : ℝ)) ρ w hu
    (fun i hi => hp i (sub hi)) dist (fun i hi => hw i (sub hi))
    (by simp only [Function.comp_apply,row,hrow]) hj
  simpa only [S,filter_filter,and_comm] using hb

end PivotBasis
end XYSort
end

-- Solutions.BlockPivots
section
namespace XYSort.Blocks
open Finset
variable {M q N n H k a : ℕ} {μ : ℕ → ℝ}
    {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℚ} {α : Fin M → Fin M → ℚ}
open scoped Classical
theorem sum_weights (w : P → ℕ) (bin : Fin M → ℕ)
    (hb : ∀ i ∈ P, bin i < N) :
    ∑ i ∈ range N, binWeight P bin (extendWeight w) i = ∑ j, w j := by
  rw [sum_binWeight, filter_true_of_mem (fun i hi => mem_range.mpr (hb _ hi)),
      ← sum_coe_sort]
  apply sum_congr rfl
  intro i _
  exact dif_pos i.property

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Convert the Gram distance certificate into the chronological coefficient
bound using Claim 5.2, working over the original pivot times. -/
theorem pivot_coefficients (h : PivotBasis g good P α)
    (L : (Fin q → ℚ) →+ E) (w : P → ℕ) (hn : 0 < n)
    (hrow : ∀ i ∈ good, ‖L (g i)‖ ≤ (n:ℝ)^5)
    (hw : ∀ i : P, ∀ y ∈ Submodule.span ℝ ((fun j : P => L (g j)) '' Set.Iio i),
      4*(n:ℝ)^5 ≤ ‖L (g i) - y‖ * 2^(w i)) :
    ∀ t ∈ good, ∀ j ∈ P.filter (· ≤ t),
      |(α t j : ℝ)| ≤ 2^(∑ i ∈ P.filter (fun i => j ≤ i ∧ i ≤ t), extendWeight w i) := by
  let ρ := fun i => 4 * (n:ℝ)^5 / 2^(extendWeight w i)
  intro t ht
  refine h.coefficient_bound L ρ (extendWeight w) (by positivity)
    (fun i hi => hrow _ (h.subset hi)) ?_ ?_ ht (hrow _ ht)
  · intro i hi y hy
    dsimp [ρ,extendWeight]
    rw [dif_pos hi,div_le_iff₀ (by positivity)]
    refine hw ⟨i,hi⟩ y (Submodule.span_mono ?_ hy)
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨hj,hlt⟩ := mem_filter.mp hj
    exact ⟨⟨j,hj⟩,hlt,rfl⟩
  · intro i _
    exact (div_mul_cancel₀ _ (by positivity : (2:ℝ)^(extendWeight w i) ≠ 0)).symm.le

/-- Combine the original forest equations, pivot identity and suffix bounds,
and gap representatives. The original u yields one common choice of pivot
values for all retained comparisons in the system. -/
theorem from_pivots
    (hn : 2 ≤ n) (hH : 0 < H) (ha : 0 < a) (hk : n^5 ≤ (2^k)^a)
    (h : PivotBasis g good P α) (u : Fin q → ℝ)
    (bin : Fin M → ℕ) (δ : Fin M → ℝ)
    (L : (Fin q → ℚ) →+ E)
    (m : Fin N → ℕ) (d : Listed m → ℝ) (c : Fin M → Listed m → ℤ)
    (hcount : q + Fintype.card (Listed m) < n^50)
    (doubling : ∀ i, i+1 < N → 2 * μ i ≤ μ (i+1))
    (hμ : ∀ i < N, 0 < μ i)
    (hmono : Monotone bin)
    (hbin : ∀ t ∈ good, bin t < N ∧ μ (bin t) ≤ δ t)
    (hd : ∀ i, μ (gapBin i) ≤ d i ∧ d i < 2 * μ (gapBin i))
    (hu : ∀ j ∈ P, δ j < 2 * μ (bin j))
    (hrow : ∀ i ∈ good, ‖L (g i)‖ ≤ (n:ℝ)^5)
    (hind : LinearIndependent ℝ (fun j : P => L (g j)))
    (hint : ∀ i j : P, ∃ z : ℤ, inner ℝ (L (g i)) (L (g j)) = (z:ℝ))
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hcausal : ∀ t ∈ good, ∀ i, c t i ≠ 0 → gapBin i ≤ bin t ∧ d i ≤ δ t)
    (he : ∀ t ∈ good,
      (∑ j, (g t j : ℝ) * u j) + Forest.eval d (c t) = 2 * δ t) :
    ∃ w : P → ℕ,
    let W := binWeight P bin (extendWeight w)
    (∑ i ∈ range N, W i) ≤ q * (5*ell n + 3) ∧
    (∀ t ∈ good, ∀ j ∈ P.filter (· ≤ t),
      |(α t j : ℝ)| ≤ 2^(∑ i ∈ Icc (bin j) (bin t), W i)) ∧
    ∃ (rep : ∀ i, ℕ → Fin (m i) → Fin (m i)) (z : ∀ i, ℕ → Fin (m i) → ℝ),
      (∀ i, ∀ r < a, (univ.image (rep i r)).card ≤ min (m i) (2^k)) ∧
      ∃ r < H, let cuts := cutResidue (allowedCuts N W) H r
               let lost := discarded good bin cuts (100 * ell n)
               lost.card ≤ good.card * (100 * ell n) / H ∧
               ∀ t ∈ good, t ∉ lost →
                 0 < blockForm cuts (bin t) (fun j : P => bin j) gapBin
                   (fun j => (α t j : ℝ)) (c t)
                   (fun j => ∑ i, (g j i : ℝ) * u i) (represented rep a z) := by
  have hn' : 0 < n := by omega
  obtain ⟨w,hw,hwSum⟩ := gram_weights (n := n) (fun i : P => L (g i)) hind hint
    (fun i => hrow i (h.subset i.property))
  refine ⟨w,?_⟩
  have hα := pivot_coefficients h L w hn' hrow hw
  refine ⟨?_,fun t ht => coefficient_by_time (α := fun j => (α t j : ℝ)) hmono (hα t ht),?_⟩
  · rw [sum_weights w bin (fun i hi => (hbin _ (h.subset hi)).1)]
    rw [Fintype.card_coe] at hwSum
    exact hwSum.trans (Nat.mul_le_mul_right _ h.size)
  have hℓ : n ≤ 2^(ell n) :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have htime (t : Fin M) (j : P) (hj : (α t j : ℝ) ≠ 0) : j.val ≤ t := by
    by_contra! hlt
    exact hj (by rw [h.causal _ _ (Or.inr hlt)]; simp)
  have hd0 (i : Listed m) : 0 ≤ d i := (hμ _ i.1.isLt).le.trans (hd i).1
  have hnum : Fintype.card P + Fintype.card (Listed m) < n^50 := by
    rw [Fintype.card_coe]
    exact (Nat.add_le_add_right h.size _).trans_lt hcount
  refine claim53 (W := binWeight P bin (extendWeight w)) hn hℓ hH ha hk good bin δ m d
    (fun j : P => bin j) (fun j => δ j) (fun j => ∑ i, (g j i : ℝ) * u i)
    (fun t j => (α t j : ℝ)) c hnum doubling hμ hbin hd
    (fun j => hu _ j.property) ?_ ?_ ?_ hc hcausal ?_
  · intro j
    have hj := h.subset j.property
    have hj0 := (hμ _ (hbin _ hj).1).trans_le (hbin _ hj).2
    refine (Forest.gap_stability_scalar (D := d) hn' hj0 (hc _ hj) (he _ hj)
      (fun i hi => ⟨hd0 i,(hcausal _ hj _ hi).2⟩) ?_).1
    intro i _
    rw [sub_self,abs_zero]
    exact div_nonneg (hd0 i) (by positivity)
  · exact fun t _ j hj => hmono (htime t j hj)
  · intro t ht j hj
    exact coefficient_by_time (α := fun i => (α t i : ℝ)) hmono (hα t ht)
      j.val (mem_filter.mpr ⟨j.property,htime t j hj⟩)
  · intro t ht
    rw [sum_coe_sort P (fun j => (α t j : ℝ) * ∑ i, (g j i : ℝ) * u i),
      ← h.real_identity u t ht]
    exact he _ ht

end XYSort.Blocks
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
/-- List each gap coordinate once, grouped by the bin of its comparison time.
The equivalence transports the original integer coefficients without duplication. -/
theorem index_gaps (bin : Fin M → ℕ) (time : G → Fin M) (hb : ∀ i, bin (time i) < N) :
    ∃ (m : Fin N → ℕ) (e : Listed m ≃ G), ∀ i, gapBin i = bin (time (e i)) := by
  let f : G → Fin N := fun i => ⟨bin (time i), hb i⟩
  let fiber := fun j : Fin N => {i : G // f i = j}
  let m := fun j => Fintype.card (fiber j)
  let e : ∀ j, Fin (m j) ≃ fiber j := fun j => (Fintype.equivFin (fiber j)).symm
  refine ⟨m,(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f),?_⟩
  rintro ⟨j,i⟩
  exact congrArg Fin.val (e j i).property.symm

theorem pivot_eval (g : Fin M → Fin q → ℤ) (h : PivotBasis (ratRows g) good P α)
    (u : Fin q → ℝ) (t : Fin M) (ht : t ∈ good) :
    Forest.eval u (g t) = ∑ j ∈ P, (α t j : ℝ) * Forest.eval u (g j) := by
  simpa only [ratRows, Rat.cast_intCast, Forest.eval] using h.real_identity u t ht

/-- A positive good comparison has a listed predecessor. Without a pivot or
listed gap at or before t, the entire right hand side of (3) vanishes. -/
theorem exists_listed_le (g : Fin M → Fin q → ℤ) (h : PivotBasis (ratRows g) good P α)
    (u : Fin q → ℝ) (time : G → Fin M) (δ : Fin M → ℝ) (c : G → ℤ)
    {t : Fin M} (ht : t ∈ good) (hδ : 0 < δ t)
    (hcausal : ∀ i, c i ≠ 0 → time i ≤ t)
    (he : Forest.eval u (g t) + Forest.eval (δ ∘ time) c = 2 * δ t) :
    ∃ j ∈ P ∪ univ.image time, j ≤ t := by
  by_contra hc
  have late (j) (hj : j ∈ P) : t < j :=
    lt_of_not_ge (fun hjt => hc ⟨j, mem_union_left _ hj, hjt⟩)
  have hzero : Forest.eval u (g t) = 0 := by
    rw [pivot_eval g h u t ht]
    exact sum_eq_zero fun j hj => by rw [h.causal _ _ (Or.inr (late j hj)),Rat.cast_zero,zero_mul]
  have czero : Forest.eval (δ ∘ time) c = 0 := by
    apply sum_eq_zero
    intro i _
    have hi : c i = 0 := by
      by_contra hn
      exact hc ⟨time i, mem_union_right _ (mem_image_of_mem _ (mem_univ i)), hcausal i hn⟩
    rw [hi,Int.cast_zero,zero_mul]
  rw [hzero,czero] at he
  linarith only [he,hδ]

/-- The original form is unchanged by the relabelling of coordinates. -/
theorem eval_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (x : G → ℝ) (c : G → ℤ) :
    Forest.eval (x ∘ e) (c ∘ e) = Forest.eval x c :=
  e.sum_comp (fun i => (c i : ℝ) * x i)

theorem mass_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (c : G → ℤ) :
    Forest.mass (c ∘ e) = Forest.mass c :=
  e.sum_comp (fun i => (c i).natAbs)

namespace Plan
end Plan
/-- Given (1), including the causal support and coefficient bounds established
by the forests, obtain the partition and the feasibility and size guarantees
of Claim 5.3. This also covers the case of no good rows. -/
theorem partition_comparisons
    (hn : 2 ≤ n) (hH : 0 < H) (ha : 0 < a) (hk : n^5 ≤ (2^k)^a)
    (good : Finset (Fin M)) (δ : Fin M → ℝ) (time : G → Fin M)
    (g : Fin M → Fin q → ℤ) (c : Fin M → G → ℤ) (u : Fin q → ℝ)
    (hcount : q + Fintype.card G < n^50)
    (hmono : Monotone δ) (hδ : ∀ t ∈ good, 0 < δ t)
    (hgap : ∀ i, 0 < δ (time i))
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hcausal : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (he : ∀ t ∈ good, Forest.eval u (g t) + Forest.eval (δ ∘ time) (c t) = 2 * δ t) :
    ∃ A : Plan M G, Valid A n H k a good time g c := by
  have hn' : 0 < n := by omega
  obtain ⟨P,α,h⟩ := chronological_pivots (ratRows g) good
  obtain ⟨hrow,hind,hint⟩ := h.euclid_data hn' (fun t ht => ⟨g t,fun _ => rfl,hg t ht⟩)
  let S := P ∪ univ.image time
  have hpos : ∀ t ∈ S, 0 < δ t := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact hδ t (h.subset ht)
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact hgap i
  obtain ⟨N,μ,bin,hN,hd,hμ,hm,hb,hu,_⟩ := binning S δ hmono hpos
  have hbin (t) (ht : t ∈ good) : bin t < N ∧ μ (bin t) ≤ δ t :=
    hb _ (exists_listed_le g h u time δ (c t) ht (hδ _ ht) (hcausal _ ht) (he _ ht))
  have htime (i : G) : time i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hbtime (i : G) := hb (time i) ⟨_,htime i,le_rfl⟩
  obtain ⟨m,e,hindex⟩ := index_gaps bin time (fun i => (hbtime i).1)
  have hnum : q + Fintype.card (Listed m) < n^50 := by rwa [Fintype.card_congr e]
  have hgapbin (i : Listed m) :
      μ (gapBin i) ≤ (δ ∘ time ∘ e) i ∧ (δ ∘ time ∘ e) i < 2 * μ (gapBin i) := by
    rw [hindex]
    exact ⟨(hbtime _).2, hu _ (htime _)⟩
  have hcc (t) (ht : t ∈ good) (i : Listed m) (hi : (c t ∘ e) i ≠ 0) :
      gapBin i ≤ bin t ∧ (δ ∘ time ∘ e) i ≤ δ t := by
    rw [hindex]
    have hj := hcausal t ht (e i) hi
    exact ⟨hm hj,hmono hj⟩
  have heq (t) (ht : t ∈ good) : (∑ j, (ratRows g t j : ℝ) * u j) +
      Forest.eval (δ ∘ time ∘ e) (c t ∘ e) = 2 * δ t := by
    rw [← Function.comp_assoc, eval_reindex]
    simpa only [ratRows,Rat.cast_intCast, Forest.eval] using he t ht
  obtain ⟨w,hw,hcoeff,rep,z,hrep,r,hr,hloss,hfeas⟩ :=
    from_pivots hn hH ha hk h u bin δ (PivotBasis.euclid q) m
      (δ ∘ time ∘ e) (fun t => c t ∘ e) hnum hd hμ hm hbin hgapbin
      (fun j hj => hu j (mem_union_left _ hj)) hrow hind hint
      (fun t ht => (mass_reindex e (c t)).le.trans (hc t ht)) hcc heq
  have hcard : N ≤ q + Fintype.card G :=
    hN.trans ((card_union_le _ _).trans
      (Nat.add_le_add h.size (card_image_le.trans (card_le_univ _))))
  exact ⟨⟨P,α,N,bin,m,e,w,rep,r⟩,h,hcard,hm,fun t ht => (hbin t ht).1,hindex,hw,hcoeff,
    hrep,hr,hloss,⟨fun j => ∑ i, (ratRows g j i : ℝ) * u i,z,hfeas⟩⟩

end XYSort.Blocks
end

-- Solutions.PivotLift
section
namespace XYSort.Blocks
open Finset
private theorem clear_pivot_denominators {q : ℕ} (x : Fin q → ℚ) :
    ∃ (s : ℤ) (u : Fin q → ℤ), 0 < s ∧ ∀ i, (u i : ℝ) = (s : ℝ) * (x i : ℝ) := by
  let d (i : Fin q) : ℤ := (x i).den
  let u (i : Fin q) := (∏ j ∈ univ.erase i, d j) * (x i).num
  have hd (i : Fin q) : 0 < d i := Nat.cast_pos.mpr (x i).den_pos
  refine ⟨∏ i, d i,u,prod_pos (fun i _ => hd i),?_⟩
  intro i
  have eq : (d i : ℝ) * (x i : ℝ) = ((x i).num : ℝ) := by
    simpa only [d, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (Rat.den_mul_eq_num (x i))
  unfold u
  rw [← prod_erase_mul univ d (mem_univ i),Int.cast_mul,Int.cast_mul,mul_assoc,eq]

/-- Lift the pivot values back to integer coordinates. A single positive
multiplier works for all good comparisons, including dependent rows. -/
theorem lift_integer {M q : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
    (h : PivotBasis (ratRows g) good P α) (v : P → ℤ) :
    ∃ (s : ℤ) (u : Fin q → ℤ), 0 < s ∧ ∀ t ∈ good,
      Forest.eval (fun i => (u i : ℝ)) (g t) =
        (s:ℝ) * ∑ j : P, (α t j : ℝ) * (v j : ℝ) := by
  let w (j : Fin M) : ℤ := if hj : j ∈ P then v ⟨j,hj⟩ else 0
  obtain ⟨x,hx⟩ := h.assignment (fun j => (w j : ℚ))
  obtain ⟨s,u,hs,hu⟩ := clear_pivot_denominators x
  refine ⟨s,u,hs,?_⟩
  intro t ht
  have eq : ∑ i, (g t i : ℝ) * (x i : ℝ) = ∑ j ∈ P, (α t j : ℝ) * (w j : ℝ) := by
    simpa only [ratRows, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (hx t ht)
  calc
    _ = (s : ℝ) * ∑ i, (g t i : ℝ) * (x i : ℝ) := by
      rw [Forest.eval,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hu,mul_left_comm]
    _ = _ := by
      rw [eq,← sum_coe_sort P (fun j => (α t j : ℝ) * (w j : ℝ))]
      simp [w]

end XYSort.Blocks
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
/-- Shift in bits, with r the bit bounds and V the pivot weights of blocks. -/
def shift (ℓ : ℕ) (r V : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ

variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem shift_step :
    shift ℓ r V (i+1) = shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ := rfl

theorem shift_gap (ℓ : ℕ) (r V : ℕ → ℕ) (hij : i < j) :
    shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k) + 100 * ℓ ≤ shift ℓ r V j := by
  induction j,hij using Nat.le_induction with
  | base =>
    rw [shift_step, sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    omega
  | succ j hj ih =>
    rw [shift_step, sum_Icc_succ_top (by omega)]
    omega

theorem blockNo_mono (C : Finset ℕ) : Monotone (blockNo C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab)

theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

/-- Aggregate the bin weights into consecutive block weights. -/
def blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) : ℕ → ℕ :=
  binWeight (range N) (blockNo C) W

theorem blockWeight_interval {a : ℕ} (C : Finset ℕ) (W : ℕ → ℕ) (hb : b < N) :
    ∑ i ∈ Icc a b, W i ≤ ∑ k ∈ Icc (blockNo C a) (blockNo C b), blockWeight N C W k := by
  rw [blockWeight, sum_binWeight]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨ha,h⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hb),
    mem_Icc.mpr ⟨blockNo_mono C ha,blockNo_mono C h⟩⟩

/-- Shifted contribution from any earlier block. The spare 100ℓ bits
absorb the polynomial coefficient and the number of summands. -/
theorem earlier_shift {α x : ℝ} (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hij : i < j)
    (hα : |α| ≤ (n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k))
    (hx : |x| ≤ 2^(r i)) :
    |α * ((2:ℝ)^(shift ℓ r V i) * x)| ≤ 2^(shift ℓ r V j) / (n:ℝ)^50 := by
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  have hgap := shift_gap ℓ r V hij
  rw [le_div_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(shift ℓ r V i))]
  calc
    _ ≤ ((n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k)) * (2^(shift ℓ r V i) * 2^(r i)) *
        (n:ℝ)^50 := by gcongr
    _ = (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * (n:ℝ)^54 := by
      rw [pow_add,pow_add]; ring
    _ ≤ (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * ((2:ℝ)^ℓ)^54 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Shift prescribed for a bin, shared by all bins of its block. -/
def binShift (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) : ℕ :=
  shift ℓ r (blockWeight N C W) (blockNo C a)

variable {P G : Type} [Fintype P] [Fintype G]
/-- A family of terms (pivots or gaps) after shifting is bounded below by
its local sum times the block scale, less a term for each variable. -/
theorem shift_family
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (p : P → ℕ) (α v : P → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i))
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k)))) :
    let f := binShift ℓ N C r W
    (2:ℝ)^(f b) * (∑ k with localBin C b (p k), α k * v k) -
        Fintype.card P * (2^(f b) / (n:ℝ)^50) ≤
      ∑ k, α k * (2^(f (p k)) * v k) := by
  intro f
  let E : ℝ := 2^(f b) / (n:ℝ)^50
  have hE : 0 ≤ E := by unfold E; positivity
  rw [sum_filter,mul_sum,← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : α k = 0
  · simp [h, show (0:ℝ) ≤ 2^(f b) / (n:ℝ)^50 from hE]
  have hl := hp k h
  split_ifs with hs
  · have eq : f (p k) = f b := by
      dsimp [f, binShift]
      rw [(blockNo_eq hl).mpr hs]
    rw [eq, mul_left_comm]
    exact sub_le_self _ hE
  · rw [mul_zero, zero_sub]
    have hij : blockNo C (p k) < blockNo C b :=
      lt_of_le_of_ne (blockNo_mono C hl) (fun he => hs ((blockNo_eq hl).mp he))
    have hα' : |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (blockNo C (p k)) (blockNo C b),
        blockWeight N C W i) :=
      (hα k h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (blockWeight_interval C W hb)) (by positivity))
    exact (abs_le.mp (earlier_shift hn hℓ hij hα' (hv k h))).1

/-- Combining the blocks, Section 5.6. For a local row with margin one,
reinserting all earlier pivot and gap terms preserves strict positivity.
The same shift function is used for every row and both families. -/
theorem shifted_row
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ) (v : P → ℝ) (D : G → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ 2^(∑ i ∈ Icc (p k) b, W i))
    (hc : Forest.mass c ≤ n^4)
    (hs : ∀ k, c k ≠ 0 → s k ≤ b)
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k))))
    (hD : ∀ k, c k ≠ 0 → |D k| ≤ 2^(r (blockNo C (s k))))
    (hlocal : 1 ≤ blockForm C b p s α c v D) :
    let f := binShift ℓ N C r W
    0 < (∑ k, α k * (2^(f (p k)) * v k)) + ∑ k, (c k : ℝ) * (2^(f (s k)) * D k) := by
  intro f
  have ha : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i) := by
    intro k hk
    have hpw : (1:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.one_le_pow 4 n hn
    exact (hα k hk).trans (le_mul_of_one_le_left (by positivity) hpw)
  have hg : ∀ k, (c k : ℝ) ≠ 0 → |(c k : ℝ)| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (s k) b, W i) := by
    intro k _
    have hm : (c k).natAbs ≤ n^4 :=
      (single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hc
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (by exact_mod_cast hm : ((c k).natAbs:ℝ) ≤ (n:ℝ)^4)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have A := shift_family hn hℓ hb p α v hp ha hv
  have B := shift_family (C := C) (r := r) hn hℓ hb s (fun k => c k) D
    (fun k h => hs k (by exact_mod_cast h)) hg (fun k h => hD k (by exact_mod_cast h))
  have small : ((Fintype.card P:ℝ) + Fintype.card G) * (2^(f b) / (n:ℝ)^50) < 2^(f b) := by
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < (2:ℝ)^(f b) / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  unfold blockForm at hlocal
  have large := mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (2:ℝ)^(f b))
  dsimp only [f] at small large ⊢
  linarith only [A,B,small,large]

end XYSort.Blocks
end

-- Solutions.Restore
section
namespace XYSort.Blocks
open Finset
variable {n M H k a q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
def bitBudget {ι : Type} [Fintype ι] (b : ι → ℕ) (v : ι → ℤ) (j : ℕ) :=
  (univ.filter (fun i => b i = j)).sup (fun i => Nat.clog 2 (v i).natAbs)

theorem enough_bits {ι : Type} [Fintype ι] (b : ι → ℕ) (v : ι → ℤ) (i : ι) :
    |(v i : ℝ)| ≤ 2 ^ bitBudget b v (b i) := by
  have h : Nat.clog 2 (v i).natAbs ≤ bitBudget b v (b i) :=
    le_sup (f := fun j => Nat.clog 2 (v j).natAbs) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have t := (Nat.le_pow_clog (by decide : 1 < 2) (v i).natAbs).trans
    (Nat.pow_le_pow_right (by decide) h)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast t

/-- Recover one integer assignment for all locally satisfied rows, using
the same powers of two for all rows and one shared positive denominator. -/
theorem Valid.restore (h : Valid A n H k a good time g c)
    (hn : 0 < n) (hcount : q + Fintype.card G < n^50)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hs : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (v : A.P → ℤ) (z : ∀ i, ℕ → Fin (A.m i) → ℤ) :
    ∃ (u : Fin q → ℤ) (d : G → ℤ), ∀ t ∈ good,
      1 ≤ A.form H a c t (fun j => (v j : ℝ)) (fun i r j => (z i r j : ℝ)) →
      0 < Forest.eval (fun i => (u i : ℝ)) (g t) + Forest.eval (fun j => (d j : ℝ)) (c t) := by
  let D := fun j : Listed A.m => ∑ r ∈ range a, z j.1 r (A.rep j.1 r j.2)
  let p := fun j : A.P => A.bin j
  let b := blockNo (A.cuts H)
  let r := fun j => max (bitBudget (b ∘ p) v j) (bitBudget (b ∘ gapBin) D j)
  let f := binShift (ell n) A.N (A.cuts H) r A.W
  let V := fun j => (2:ℤ)^(f (p j)) * v j
  let d' := fun i => (2:ℤ)^(f (gapBin i)) * D i
  obtain ⟨s,u,spos,hu⟩ := lift_integer h.basis V
  let d := fun i : G => s * d' (A.e.symm i)
  refine ⟨u,d,?_⟩
  intro t ht margin
  have size : Fintype.card A.P + Fintype.card (Listed A.m) < n^50 := by
    rw [Fintype.card_coe,Fintype.card_congr A.e]
    exact (Nat.add_le_add_right h.basis.size _).trans_lt hcount
  have caus (j : A.P) (ne : (A.α t j : ℝ) ≠ 0) : j.val ≤ t := by
    by_contra! hj
    exact ne (by rw [h.basis.causal t j (Or.inr hj),Rat.cast_zero])
  have vold (j : A.P) : |(v j : ℝ)| ≤ 2^(r (b (p j))) :=
    (enough_bits (b ∘ p) v j).trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have dold (i : Listed A.m) : |(D i : ℝ)| ≤ 2^(r (b (gapBin i))) :=
    (enough_bits (b ∘ gapBin) D i).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have heq : (fun i => (D i : ℝ)) =
      represented A.rep a (fun i r j => (z i r j : ℝ)) := by
    funext j
    simp [D,represented]
  have he : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have sh := shifted_row (C := A.cuts H) (W := A.W) (r := r) hn he (h.rowBin t ht) size
    p gapBin (fun j => (A.α t j : ℝ)) (c t ∘ A.e) (fun j => (v j : ℝ)) (fun i => (D i : ℝ))
    (fun j hj => h.mono (caus j hj))
    (fun j hj => h.coeff t ht j (mem_filter.mpr ⟨j.property,caus j hj⟩))
    ((mass_reindex A.e (c t)).le.trans (hc t ht))
    (fun i hi => (h.gapBin_eq i).le.trans (h.mono (hs t ht (A.e i) hi)))
    (fun j _ => vold j) (fun i _ => dold i) (by rw [heq]; exact margin)
  have hD : Forest.eval (fun j => (d j : ℝ)) (c t) =
      (s:ℝ) * ∑ i, (c t (A.e i):ℝ) * (d' i : ℝ) := by
    rw [← eval_reindex A.e,Forest.eval,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,d,Equiv.symm_apply_apply,Int.cast_mul,mul_left_comm]
  rw [hu t ht,hD,← mul_add]
  apply mul_pos (Int.cast_pos.mpr spos)
  simpa only [V,d',Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Function.comp_apply,f] using sh

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

theorem pivot_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (j : A.P) (hj : j ∈ A.pivotTerms H t) : Sum.inl j ∈ A.cols H a b := by
  have local' := (mem_filter.mp hj).2
  refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
  exact ((blockNo_eq local'.1).mpr local').trans ht

theorem gap_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (i : Listed A.m) (hi : i ∈ A.gapTerms H t) (r : ℕ) (hr : r ∈ range a) :
    A.chosen i r ∈ A.cols H a b := by
  have local' := (mem_filter.mp hi).2
  refine mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_biUnion.mpr ⟨r,hr,?_⟩⟩)
  · exact ((blockNo_eq local'.1).mpr local').trans ht
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i.2))

theorem coeff_sum (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (f : A.Coord → ℝ) :
    ∑ x ∈ A.cols H a b, (A.coeff H a c t x : ℝ) * f x =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  simp only [coeff,Rat.cast_add,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_intCast,
    add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  unfold form blockForm
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    rw [sum_ite_eq,if_pos (A.pivot_mem ht j hj)]
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm,represented,mul_sum]
    refine sum_congr rfl ?_
    intro r hr
    rw [sum_ite_eq,if_pos (A.gap_mem ht i hi r hr)]
    rfl

theorem eval_of_coord (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b)
    (x : Fin (A.cols H a b).card → ℝ) (f : A.Coord → ℝ)
    (hf : ∀ j : A.cols H a b, f j = x (A.index H a b j)) :
    ∑ j, (A.matrix H a b c t j : ℝ) * x j =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  rw [← A.coeff_sum c ht,← sum_coe_sort (A.cols H a b),← (A.index H a b).sum_comp]
  apply sum_congr rfl
  intro j _
  rw [matrix,Equiv.symm_apply_apply,hf]

/-- Embed a block vector by setting other coordinates to zero. -/
noncomputable def assign (H a b : ℕ) (x : Fin (A.cols H a b).card → ℝ)
    (j : A.Coord) : ℝ :=
  if hj : j ∈ A.cols H a b then x (A.index H a b ⟨j,hj⟩) else 0

/-- Combine independently chosen block vectors. -/
noncomputable def assignAll (H a : ℕ) (x : ∀ b, Fin (A.cols H a b).card → ℝ)
    (j : A.Coord) : ℝ :=
  A.assign H a (A.coordBlock H j) (x _) j

theorem eval_all (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (x : ∀ b, Fin (A.cols H a b).card → ℝ) :
    ∑ j, (A.matrix H a b c t j : ℝ) * x b j =
      A.form H a c t (fun j => A.assignAll H a x (.inl j))
        (fun i r j => A.assignAll H a x (A.repCol i r j)) := by
  apply A.eval_of_coord c ht
  intro j
  unfold assignAll
  rw [A.coordBlock_eq j.property]
  exact dif_pos j.property

end Plan
namespace Valid
variable [Fintype G] {A : Plan M G} {good : Finset (Fin M)}
  {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
/-- For each block there is one vector with margin one on all its retained
rows. Consequently the same vector works for every sample with repetitions. -/
theorem unit_margin (h : Valid A n H k a good time g c) (b : ℕ) :
    ∃ x : Fin (A.cols H a b).card → ℝ, ∀ t ∈ good, t ∉ A.lost n H good →
      blockNo (A.cuts H) (A.bin t) = b → 1 ≤ ∑ j, (A.matrix H a b c t j : ℝ) * x j := by
  obtain ⟨v,z,hpos⟩ := h.feasible
  let f : A.Coord → ℝ := Sum.elim v (fun j => z j.1 j.2.1 j.2.2)
  let x := fun j => f ((A.index H a b).symm j).val
  let score := fun t => A.form H a c t v z
  let S := good \ A.lost n H good
  have pos (t) (ht : t ∈ S) : 0 < score t :=
    hpos t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  let scale := ∑ t ∈ S, 1 / score t
  refine ⟨fun j => x j * scale,?_⟩
  intro t ht hk hb
  have hmem : t ∈ S := mem_sdiff.mpr ⟨ht,hk⟩
  have hle : 1 / score t ≤ scale := single_le_sum
    (f := fun i => 1 / score i) (fun i hi => div_nonneg zero_le_one (pos i hi).le) hmem
  have heq : ∑ j, (A.matrix H a b c t j : ℝ) * x j = score t := by
    exact A.eval_of_coord c hb x f (by intro j; simp [x])
  simp only [← mul_assoc,← sum_mul,heq]
  exact (mul_div_cancel₀ 1 (pos _ hmem).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hle (pos _ hmem).le)

/-- A block carrying at least one remaining comparison has at least one variable. -/
theorem cols_pos (h : Valid A n H k a good time g c) {t : Fin M}
    (ht : t ∈ good) (hkeep : t ∉ A.lost n H good)
    (hb : blockNo (A.cuts H) (A.bin t) = b) : 1 ≤ (A.cols H a b).card := by
  obtain ⟨x,hx⟩ := h.unit_margin b
  have hy := hx _ ht hkeep hb
  by_contra! hz
  have he : (A.cols H a b).card = 0 := by omega
  have : IsEmpty (Fin (A.cols H a b).card) := by rw [he]; infer_instance
  simp at hy
  exact not_lt_of_ge hy zero_lt_one

end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
open Finset
variable {G : Type} {M H a : ℕ} (A : Plan M G)
  {r : ℕ → ℕ} {x : ∀ b, Fin (A.cols H a b).card → ℝ}
theorem assign_integer (hx : ∀ b j, ∃ z : ℤ, x b j = z) (i : A.Coord) :
    ∃ z : ℤ, A.assignAll H a x i = z := by
  unfold assignAll assign
  split
  · exact hx _ _
  · exact ⟨0,Int.cast_zero.symm⟩

end XYSort.Blocks.Plan
end

-- Solutions.ActiveBlocks
section
namespace XYSort.Blocks
open Finset
variable {M k : ℕ} {S : Finset (Fin M)} {b : Fin M → ℕ}
theorem row_partition (S : Finset (Fin M)) (b : Fin M → ℕ) :
    ∃ k ≤ S.card, Nonempty (RowPartition S b k) := by
  let I := S.image b
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let R := fun i => S.filter fun t => b t = (e i).val
  let g := fun i => (Fintype.equivFinOfCardEq (Fintype.card_coe (R i))).symm
  let row := fun i (j : Fin (R i).card) => (g i j).val
  have hsum (f : Fin M → ℕ) :
      ∑ t ∈ S, f t = ∑ i, ∑ j, f (row i j) := by
    have hI : ∀ t ∈ S, b t ∈ I := fun _ ht => mem_image_of_mem _ ht
    let F := fun a => ∑ t ∈ S with b t = a, f t
    calc
      _ = ∑ a ∈ I, F a := (sum_fiberwise_of_maps_to hI f).symm
      _ = ∑ a : I, F a := (sum_coe_sort I F).symm
      _ = ∑ i, F (e i) := (Equiv.sum_comp e (fun a => F a.val)).symm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        exact (sum_coe_sort (R i) f).symm.trans
          (Equiv.sum_comp (g i) (fun t => f t.val)).symm
  refine ⟨I.card,card_image_le,⟨⟨fun i => (e i).val,?_,fun i => (R i).card,?_,row,?_,?_,?_,?_⟩⟩⟩
  · exact fun i j hij => e.injective (Subtype.ext hij)
  · intro i
    obtain ⟨t,ht,he⟩ := mem_image.mp (e i).property
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩⟩
  · exact fun i j => (mem_filter.mp (g i j).property).1
  · exact fun i j => (mem_filter.mp (g i j).property).2
  · simpa using (hsum fun _ => 1).symm
  · intro f _
    simp only [card_filter]
    exact hsum (fun t => if f t then 1 else 0)

/-- Place each block's own vector at its original label, with zero vectors
at all other labels. The dimensions may vary between blocks. -/
theorem RowPartition.extend {d : ℕ → ℕ} (h : RowPartition S b k)
    (x : ∀ i, Fin (d (h.id i)) → ℤ) :
    ∃ z : ∀ t, Fin (d t) → ℤ, ∀ i, z (h.id i) = x i := by
  let y := fun i (j : ℕ) => if hj : j < d (h.id i) then x i ⟨j,hj⟩ else 0
  let z := Function.extend h.id y (fun _ _ => 0)
  refine ⟨fun t j => z t j.val,?_⟩
  intro i
  funext j
  change z (h.id i) j.val = x i j
  unfold z
  rw [h.inj.extend_apply]
  exact dif_pos j.isLt

end XYSort.Blocks
end

-- Solutions.RestoreMatrix
section
namespace XYSort.Blocks
open Finset
variable {M q H n k a l : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
theorem Valid.restore_matrix (h : Valid A n H k a good time g c)
    (hn : 0 < n) (hcount : q + Fintype.card G < n^50)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hs : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (R : RowPartition (A.kept n H good) (A.block H) l)
    (x : ∀ i, Fin (A.cols H a (R.id i)).card → ℤ) :
    ∃ (u : Fin q → ℤ) (d : G → ℤ), ∀ i j,
      1 ≤ ∑ r, (A.matrix H a (R.id i) c (R.row i j) r : ℝ) * (x i r : ℝ) →
      0 < Forest.eval (fun t => (u t : ℝ)) (g (R.row i j)) +
        Forest.eval (fun t => (d t : ℝ)) (c (R.row i j)) := by
  obtain ⟨y,hy⟩ := R.extend (d := fun b => (A.cols H a b).card) x
  let Y := fun b j => (y b j : ℝ)
  choose V hV using A.assign_integer (H := H) (a := a) (x := Y) (fun b j => ⟨y b j,rfl⟩)
  obtain ⟨u,d,ok⟩ := h.restore hn hcount hc hs
    (fun j => V (.inl j)) (fun i r j => V (A.repCol i r j))
  refine ⟨u,d,?_⟩
  intro i j margin
  apply ok _ (mem_sdiff.mp (R.mem i j)).1
  have eq := A.eval_all (H := H) (t := R.row i j) (b := R.id i) c (R.label i j) Y
  simp only [hV,Y,hy] at eq
  exact margin.trans_eq eq

end XYSort.Blocks
end

-- Solutions.Growth
section
namespace XYSort
open Finset
variable {n M q b T : ℕ}
/-- The first b requests in a set, in chronological order. -/
def early (b : ℕ) (S : Finset (Fin M)) :=
  S.filter (fun i => (S.filter (· < i)).card < b)

theorem early_card_le (b : ℕ) (S : Finset (Fin M)) : (early b S).card ≤ b := by
  by_cases h : (early b S).Nonempty
  · let i := (early b S).max' h
    have hi := (mem_filter.mp ((early b S).max'_mem h)).2
    have sub : early b S ⊆ insert i (S.filter (· < i)) := by
      intro j hj
      have hj' : j ≤ i := (early b S).le_max' j hj
      rcases hj'.eq_or_lt with e|lt
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hj).1,lt⟩)
    apply (card_le_card sub).trans
    rw [card_insert_of_notMem (by simp)]
    exact hi
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem early_card (b : ℕ) (S : Finset (Fin M)) (hs : b ≤ S.card) :
    (early b S).card = b := by
  apply le_antisymm (early_card_le b S)
  by_cases h : (S \ early b S).Nonempty
  · let i := (S \ early b S).min' h
    have hi : i ∈ S \ early b S := min'_mem _ _
    obtain ⟨his,hin⟩ := mem_sdiff.mp hi
    have hb : b ≤ (S.filter (· < i)).card :=
      le_of_not_gt fun lt => hin (mem_filter.mpr ⟨his,lt⟩)
    apply hb.trans
    apply card_le_card
    intro j hj
    obtain ⟨hjs,hji⟩ := mem_filter.mp hj
    by_contra hne
    have : i ≤ j := min'_le _ j (mem_sdiff.mpr ⟨hjs,hne⟩)
    exact (not_le.mpr hji) this
  · exact hs.trans (card_le_card fun i hi => by
      by_contra hn
      exact h ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩)

theorem early_before {S : Finset (Fin M)} {i j : Fin M}
    (hi : i ∈ early b S) (hj : j ∈ S) (hne : j ∉ early b S) : i < j := by
  by_contra! ge
  apply hne
  refine mem_filter.mpr ⟨hj,lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp hi).2⟩
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_lt_of_le (mem_filter.mp hk).2 ge⟩

def comp (c : Fin n → Fin n) (v : Fin n) :=
  univ.filter fun u => c u = c v

def level (c : Fin n → Fin n) (v : Fin n) := Nat.log 2 (comp c v).card

def charge (c : Fin n → Fin n) (l r : Fin n) :=
  if (comp c l).card ≤ (comp c r).card then l else r

abbrev ReqKey (n q : ℕ) := Fin q × Fin n × ℕ

def reqKeys (n q : ℕ) : Finset (ReqKey n q) :=
  univ ×ˢ (univ ×ˢ range (Nat.log 2 n + 1))

def reqKey (c : Fin n → Fin n) (l r : Fin n) (t : Fin q) : ReqKey n q :=
  (t, charge c l r, level c (charge c l r))

def reqGroup (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r : ℕ) (g : ReqKey n q) :=
  univ.filter (fun i => C r i (L i) ≠ C r i (R i) ∧ reqKey (C r i) (L i) (R i) (tag i) = g)

theorem level_le (c : Fin n → Fin n) (v : Fin n) : level c v ≤ Nat.log 2 n :=
  Nat.log_mono_right (by simpa using card_le_univ (comp c v))

theorem key_mem (c : Fin n → Fin n) (l r : Fin n) (t : Fin q) :
    reqKey c l r t ∈ reqKeys n q := by
  simp only [reqKey,reqKeys,mem_product,mem_univ,mem_range,true_and]
  exact Nat.lt_succ_of_le (level_le _ _)

theorem level_mono {c c' : Fin n → Fin n}
    (h : ∀ u v, c u = c v → c' u = c' v) (v : Fin n) :
    level c v ≤ level c' v := by
  apply Nat.log_mono_right
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,h u v (mem_filter.mp hu).2⟩

theorem charged_gain {c c' : Fin n → Fin n} (h : ∀ u v, c u = c v → c' u = c' v)
    (l r : Fin n) (hne : c l ≠ c r) (he : c' l = c' r) :
    level c (charge c l r) + 1 ≤ level c' (charge c l r) := by
  let v := charge c l r
  have hvl : (comp c v).card ≤ (comp c l).card := by
    simp only [v,charge]; split <;> omega
  have hvr : (comp c v).card ≤ (comp c r).card := by
    simp only [v,charge]; split <;> omega
  have hcv : c' v = c' l := by
    simp only [v,charge]; split <;> simp [he]
  have disj : Disjoint (comp c l) (comp c r) := by
    apply disjoint_left.mpr
    intro u hl hr
    exact hne ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2)
  have sub : comp c l ∪ comp c r ⊆ comp c' v := by
    intro u hu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hcv]
    rcases mem_union.mp hu with hl | hr
    · exact h _ _ (mem_filter.mp hl).2
    · exact (h _ _ (mem_filter.mp hr).2).trans he.symm
  have hpos : 0 < (comp c v).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hsum := card_le_card sub
  rw [card_union_of_disjoint disj] at hsum
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_succ]
  change 2 ^ Nat.log 2 (comp c v).card * 2 ≤ (comp c' v).card
  have := Nat.pow_log_le_self 2 hpos.ne'
  omega

def exceptional (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r b : ℕ) :=
  (reqKeys n q).biUnion fun g => early b (reqGroup C L R tag r g)

theorem exceptional_bound (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r b : ℕ) :
    (exceptional C L R tag r b).card ≤ q*n*(Nat.log 2 n + 1)*b := by
  unfold exceptional
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => b) (fun _ _ => early_card_le b _)).trans
  simp [sum_const,reqKeys,card_product,mul_assoc]

theorem one_round_gain (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r : ℕ)
    (hr : ∀ i u v, C r i u = C r i v → C (r+1) i u = C (r+1) i v)
    (ht : ∀ i j, i ≤ j → ∀ u v, C (r+1) i u = C (r+1) i v → C (r+1) j u = C (r+1) j v)
    (hit : ∀ g ∈ reqKeys n q, b ≤ (reqGroup C L R tag r g).card →
      ∃ i ∈ early b (reqGroup C L R tag r g), C (r+1) i (L i) = C (r+1) i (R i))
    (j : Fin M) (hjne : C r j (L j) ≠ C r j (R j)) (hj : j ∉ exceptional C L R tag r b) :
    level (C r j) (L j) + level (C r j) (R j) + 1 ≤
    level (C (r+1) j) (L j) + level (C (r+1) j) (R j) := by
  let g := reqKey (C r j) (L j) (R j) (tag j)
  let S := reqGroup C L R tag r g
  have hg : g ∈ reqKeys n q := key_mem _ _ _ _
  have hjs : j ∈ S := mem_filter.mpr ⟨mem_univ _,hjne,rfl⟩
  have hjnearly : j ∉ early b S := fun h => hj (mem_biUnion.mpr ⟨g,hg,h⟩)
  have hsize : b ≤ S.card := by
    by_contra! h
    exact hjnearly (mem_filter.mpr ⟨hjs,(card_filter_le S (· < j)).trans_lt h⟩)
  obtain ⟨i,hi,join⟩ := hit g hg hsize
  have hij := early_before hi hjs hjnearly
  have his : i ∈ S := (mem_filter.mp hi).1
  obtain ⟨hine,heq⟩ := (mem_filter.mp his).2
  have same : charge (C r i) (L i) (R i) = charge (C r j) (L j) (R j) :=
    congrArg (fun k : ReqKey n q => k.2.1) heq
  have eqlevel : level (C r i) (charge (C r i) (L i) (R i)) =
      level (C r j) (charge (C r j) (L j) (R j)) :=
    congrArg (fun k : ReqKey n q => k.2.2) heq
  have step := (charged_gain (hr i) (L i) (R i) hine join).trans
    (level_mono (ht i j hij.le) _)
  rw [eqlevel,same] at step
  have hl := level_mono (hr j) (L j)
  have hu := level_mono (hr j) (R j)
  unfold charge at step
  split at step <;> omega

theorem growth_bound (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q)
    (hr : ∀ r < T, ∀ i u v, C r i u = C r i v → C (r+1) i u = C (r+1) i v)
    (ht : ∀ r ≤ T, ∀ i j, i ≤ j → ∀ u v, C r i u = C r i v → C r j u = C r j v)
    (hT : 2 * Nat.log 2 n < T)
    (hit : ∀ r < T, ∀ g ∈ reqKeys n q, b ≤ (reqGroup C L R tag r g).card →
      ∃ i ∈ early b (reqGroup C L R tag r g), C (r+1) i (L i) = C (r+1) i (R i)) :
    (univ.filter (fun i => C T i (L i) ≠ C T i (R i))).card ≤ T * (q*n*(Nat.log 2 n + 1)*b) := by
  let B := fun r => exceptional C L R tag r b
  have sub : univ.filter (fun i => C T i (L i) ≠ C T i (R i)) ⊆ (range T).biUnion B := by
    intro i hi
    have hne : ∀ r ≤ T, C r i (L i) ≠ C r i (R i) := by
      intro r hrt he
      apply (mem_filter.mp hi).2
      suffices ∀ s, r ≤ s → s ≤ T → C s i (L i) = C s i (R i) from this T hrt le_rfl
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact fun _ => he
      | succ s hs ih => exact fun h => hr s h i _ _ (ih (by omega))
    by_contra he
    have gain : ∀ r ≤ T, r ≤ level (C r i) (L i) + level (C r i) (R i) := by
      intro r hrt
      induction r with
      | zero => omega
      | succ r ih =>
        have out : i ∉ B r := fun h => he (mem_biUnion.mpr ⟨r,mem_range.mpr hrt,h⟩)
        exact (Nat.succ_le_succ (ih (by omega))).trans
          (one_round_gain C L R tag r (hr r hrt) (ht (r+1) hrt) (hit r hrt)
            i (hne r (by omega)) out)
    have lim := gain T le_rfl
    have hl := level_le (C T i) (L i)
    have hu := level_le (C T i) (R i)
    omega
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa [sum_const] using sum_le_sum (s := range T)
    (fun r _ => exceptional_bound C L R tag r b)

end XYSort
end

-- Solutions.HitBound
section
namespace XYSort
open Finset
variable {n d r : ℕ} [NeZero d]
abbrev noHit (E : Finset (Fin n × Fin n)) (x : SubsetTape n d) : Prop :=
  ∀ e ∈ E, ¬ (x.1 e.1 = 0 ∧ x.2 e.2 = 0)

private def chosen (i : Fin n) (x : Fin n → Fin d) : ℝ :=
  if x i = 0 then d else 0

private theorem chosen_sum (i : Fin n) (f : (Fin n → Fin d) → ℝ)
    (hf : ∀ x v, f (Function.update x i v) = f x) :
    (∑ x, chosen i x * f x) = ∑ x, f x := by
  let swap : ((Fin n → Fin d) × Fin d) → ((Fin n → Fin d) × Fin d) :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have inv (z) : swap (swap z) = z := by simp [swap]
  have eq : (∑ z : (Fin n → Fin d) × Fin d, chosen i z.1 * f z.1) =
      ∑ z : (Fin n → Fin d) × Fin d, chosen i (swap z).1 * f (swap z).1 := by
    exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun z _ => inv z) (fun z _ => inv z)
      (fun z _ => by rw [inv])
  simp only [Fintype.sum_prod_type, swap, hf, chosen, Function.update_self, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at eq
  have h : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  apply mul_left_cancel₀ h
  simpa only [chosen, ite_mul, zero_mul] using eq

private theorem chosen_mean (i : Fin n) :
    ∑ x : Fin n → Fin d, chosen i x = (Fintype.card (Fin n → Fin d) : ℝ) := by
  simpa using chosen_sum i (fun _ : Fin n → Fin d => 1) (fun _ _ => rfl)

private theorem joint_chosen (i j : Fin n) :
    (∑ x : Fin n → Fin d, chosen i x * chosen j x) =
     (if j = i then (d : ℝ) else 1) * Fintype.card (Fin n → Fin d) := by
  by_cases h : j = i
  · subst j
    have id (x : Fin n → Fin d) : chosen i x * chosen i x = (d : ℝ) * chosen i x := by
      unfold chosen; split <;> simp
    simp_rw [id]
    rw [← mul_sum, chosen_mean, if_true]
  · rw [chosen_sum i (chosen j) (by intros; simp [chosen,h]),chosen_mean,if_neg h,one_mul]

private def score (e : Fin n × Fin n) (x : SubsetTape n d) : ℝ :=
  chosen e.1 x.1 * chosen e.2 x.2

private theorem score_mean (e : Fin n × Fin n) :
    (∑ x : SubsetTape n d, score e x) = (Fintype.card (SubsetTape n d) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [score, ← mul_sum, ← sum_mul, chosen_mean, SubsetTape, Fintype.card_prod, Nat.cast_mul]

private theorem score_joint (e f : Fin n × Fin n) :
    (∑ x : SubsetTape n d, score e x * score f x) =
      (if f.1 = e.1 then (d:ℝ) else 1) * (if f.2 = e.2 then (d:ℝ) else 1) *
        Fintype.card (SubsetTape n d) := by
  have rearr (x y : Fin n → Fin d) : score e (x,y) * score f (x,y) =
      chosen e.1 x * chosen f.1 x * (chosen e.2 y * chosen f.2 y) := by unfold score; ring
  rw [Fintype.sum_prod_type]
  simp only [rearr, ← mul_sum, ← sum_mul, joint_chosen, SubsetTape, Fintype.card_prod, Nat.cast_mul]
  ring

private theorem score_cov (e f : Fin n × Fin n) :
    (∑ x : SubsetTape n d, (score e x - 1) * (score f x - 1)) ≤
      ((if f = e then (d:ℝ)^2 else 0) + (if f.1 = e.1 then (d:ℝ) else 0) +
        (if f.2 = e.2 then (d:ℝ) else 0)) * Fintype.card (SubsetTape n d) := by
  have exp (x : SubsetTape n d) : (score e x - 1) * (score f x - 1) =
      score e x * score f x - score e x - score f x + 1 := by ring
  simp only [exp, sum_add_distrib,sum_sub_distrib,score_joint,score_mean,sum_const,
    card_univ,nsmul_eq_mul,mul_one,Prod.ext_iff]
  by_cases l : f.1 = e.1 <;> by_cases r : f.2 = e.2 <;>
    simp only [l, r, and_self, true_and, false_and, if_true, if_false,one_mul,mul_one] <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (SubsetTape n d)),
      Nat.cast_nonneg (α := ℝ) d]

theorem hit_bound (E : Finset (Fin n × Fin n)) (hn : 0 < E.card)
    (hl : ∀ i, (E.filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ i, (E.filter (fun e => e.2 = i)).card ≤ 2*r) :
    ((univ.filter (fun x : SubsetTape n d => noHit E x)).card : ℝ) /
      (Fintype.card (SubsetTape n d) : ℝ) ≤ ((d:ℝ)^2 + 4*r*d) / E.card := by
  let C : ℝ := Fintype.card (SubsetTape n d)
  let S (x : SubsetTape n d) := ∑ e ∈ E, (score e x - 1)
  let B := univ.filter fun x : SubsetTape n d => noHit E x
  have cp : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0:ℝ) < E.card := Nat.cast_pos.mpr hn
  have off (x) (hx : x ∈ B) : S x = -(E.card : ℝ) := by
    have he (e) (h : e ∈ E) : score e x = 0 := by
      have hs : ¬ (x.1 e.1 = 0 ∧ x.2 e.2 = 0) := (mem_filter.mp hx).2 e h
      by_cases h1 : x.1 e.1 = 0
      · have h2 : x.2 e.2 ≠ 0 := fun eq => hs ⟨h1,eq⟩
        simp [score,chosen,h2]
      · simp [score,chosen,h1]
    unfold S
    rw [sum_sub_distrib,sum_eq_zero he,sum_const,nsmul_eq_mul,mul_one,zero_sub]
  have low : (B.card:ℝ) * (E.card:ℝ)^2 ≤ ∑ x : SubsetTape n d, (S x)^2 := by
    calc
      _ = ∑ _x ∈ B, (E.card:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ x ∈ B, (S x)^2 := by
        exact sum_congr rfl (fun x hx => by rw [off x hx,neg_sq])
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
  have one (e) (he : e ∈ E) :
      (∑ f ∈ E, ∑ x : SubsetTape n d, (score e x - 1) * (score f x - 1)) ≤
        ((d:ℝ)^2 + 4*r*d) * C := by
    apply (sum_le_sum (fun f _ => score_cov (d := d) e f)).trans
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ cp.le
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos he,← sum_filter,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have l : ((E.filter (fun f => f.1 = e.1)).card : ℝ) ≤ 2*r := by exact_mod_cast hl e.1
    have h : ((E.filter (fun f => f.2 = e.2)).card : ℝ) ≤ 2*r := by exact_mod_cast hr e.2
    linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]
  have upper : (∑ x, (S x)^2) ≤ (E.card:ℝ) * (((d:ℝ)^2 + 4*r*d) * C) := by
    simp only [S, sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (SubsetTape n d))) (t := E)]
    simpa only [sum_const,nsmul_eq_mul,sq] using sum_le_sum one
  apply (div_le_div_iff₀ cp hp).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith only [low,upper]

theorem hit_bound_repeated (E : Finset (Fin n × Fin n)) (hn : 0 < E.card)
    (hl : ∀ i, (E.filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ i, (E.filter (fun e => e.2 = i)).card ≤ 2*r) (ℓ : ℕ) :
    ((univ.filter (fun xs : Fin ℓ → SubsetTape n d => ∀ i, noHit E (xs i))).card : ℝ) /
      (Fintype.card (Fin ℓ → SubsetTape n d) : ℝ) ≤ (((d:ℝ)^2 + 4*r*d) / E.card)^ℓ := by
  let P := fun x : SubsetTape n d => noHit E x
  let e : {xs : Fin ℓ → SubsetTape n d // ∀ i, P (xs i)} ≃ (Fin ℓ → {x // P x}) :=
    ⟨fun xs i => ⟨xs.1 i,xs.2 i⟩, fun ys => ⟨fun i => (ys i).1,fun i => (ys i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_subtype,Fintype.card_fin] at he
  change ((univ.filter (fun xs : Fin ℓ → SubsetTape n d => ∀ i, P (xs i))).card : ℝ) / _ ≤ _
  rw [he,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (hit_bound (d := d) E hn hl hr) _

end XYSort
end

-- Solutions.Light
section
namespace XYSort
open Finset
variable {M n v q r : ℕ}
def crossInstances (tag : Fin M → Fin q) (V : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (proj : IndexPair n → Fin n)
    (t : Fin q) (w : Fin v) (j : Fin n) :=
  univ.filter fun i => tag i = t ∧ V i = w ∧ proj (idx i) = j

/-- Chronological condition on the subsequence of light requests. -/
def lightAt (tag : Fin M → Fin q) (V : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (proj : IndexPair n → Fin n) (r : ℕ) :=
  ∀ i, ((crossInstances tag V idx proj (tag i) (V i) (proj (idx i))).filter
    (fun j => j ≤ i)).card < r

def Light (tag : Fin M → Fin q) (L R : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (r : ℕ) :=
  lightAt tag L idx Prod.fst r ∧ lightAt tag R idx Prod.fst r ∧
  lightAt tag L idx Prod.snd r ∧ lightAt tag R idx Prod.snd r

theorem light_count {tag : Fin M → Fin q} {V : Fin M → Fin v}
    {idx : Fin M → IndexPair n} {proj : IndexPair n → Fin n}
    (hl : lightAt tag V idx proj r) (t : Fin q) (w : Fin v) (j : Fin n) :
    (crossInstances tag V idx proj t w j).card ≤ r := by
  let S := crossInstances tag V idx proj t w j
  by_cases hs : S.Nonempty
  · let i := S.max' hs
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp (S.max'_mem hs)).2
    have h := hl i
    change tag i = t at h1
    change V i = w at h2
    change proj (idx i) = j at h3
    rw [h1,h2,h3] at h
    exact le_trans (card_le_card fun x hx => mem_filter.mpr ⟨hx,S.le_max' x hx⟩) h.le
  · change S.card ≤ r
    simp [not_nonempty_iff_eq_empty.mp hs]

variable (C : ℕ → Fin M → Fin v → Fin v) (L R : Fin M → Fin v)
  (tag : Fin M → Fin q) (idx : Fin M → IndexPair n)
def requestEdges (a b : ℕ) (g : ReqKey v q) :=
  (early b (reqGroup C L R tag a g)).image idx

theorem member_charged {a b : ℕ} {g : ReqKey v q} {i : Fin M}
    (hi : i ∈ early b (reqGroup C L R tag a g)) :
    tag i = g.1 ∧ (L i = g.2.1 ∨ R i = g.2.1) := by
  have eq := (mem_filter.mp (mem_filter.mp hi).1).2.2
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg (fun z => z.2.1) eq
  refine ⟨h1,?_⟩
  simp only [reqKey,charge] at h2
  split at h2
  · exact Or.inl h2
  · exact Or.inr h2

theorem request_card (a b : ℕ) (g : ReqKey v q)
    (matchidx : ∀ i j, tag i = tag j → idx i = idx j → i = j)
    (hs : b ≤ (reqGroup C L R tag a g).card) :
    (requestEdges C L R tag idx a b g).card = b := by
  unfold requestEdges
  rw [card_image_iff.mpr,early_card b _ hs]
  intro i hi j hj
  exact matchidx i j ((member_charged C L R tag hi).1.trans
    (member_charged C L R tag hj).1.symm)

theorem request_degree (a b : ℕ) (g : ReqKey v q)
    (proj : IndexPair n → Fin n) (hl : lightAt tag L idx proj r)
    (hr : lightAt tag R idx proj r) (j : Fin n) :
    ((requestEdges C L R tag idx a b g).filter (fun e => proj e = j)).card ≤ 2*r := by
  let A := crossInstances tag L idx proj g.1 g.2.1 j
  let B := crossInstances tag R idx proj g.1 g.2.1 j
  have hsub : (requestEdges C L R tag idx a b g).filter (fun e => proj e = j) ⊆
      (A ∪ B).image idx := by
    intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hv⟩ := member_charged C L R tag hi
    refine mem_image.mpr ⟨i,mem_union.mpr ?_,rfl⟩
    exact hv.imp (fun h => mem_filter.mpr ⟨mem_univ _,ht,h,hj⟩)
      (fun h => mem_filter.mpr ⟨mem_univ _,ht,h,hj⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le A B).trans
    (Nat.add_le_add (light_count hl _ _ _) (light_count hr _ _ _))))

end XYSort
end

-- Solutions.RequestComponents
section
namespace XYSort
variable {v M T : ℕ} (L R : Fin M → Fin v) (fire : Fin T → Fin M → Prop)
/-- Two vertices agree on every assignment constant across previously fired edges. -/
def joinedBy (r : ℕ) (i : Fin M) (u w : Fin v) : Prop :=
  ∀ f : Fin v → Fin v,
    (∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) → f u = f w

private theorem rep_exists (r : ℕ) (i : Fin M) (u : Fin v) :
    ∃ w, joinedBy L R fire r i u w := ⟨u,fun _ _ => rfl⟩

/-- Pick one representative for each component. Its label depends only on the component. -/
noncomputable def reqC (r : ℕ) (i : Fin M) (u : Fin v) : Fin v :=
  Classical.choose (rep_exists L R fire r i u)

theorem reqC_eq_iff (r : ℕ) (i : Fin M) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w ↔ ∀ f : Fin v → Fin v,
      (∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) → f u = f w := by
  constructor
  · intro e f hf
    have hu : f u = f (reqC L R fire r i u) :=
      Classical.choose_spec (rep_exists L R fire r i u) f hf
    have hw : f w = f (reqC L R fire r i w) :=
      Classical.choose_spec (rep_exists L R fire r i w) f hf
    rw [hu,hw,e]
  · intro h
    have eq : joinedBy L R fire r i u = joinedBy L R fire r i w := by
      funext z
      apply propext
      exact ⟨fun a f hf => (h f hf).symm.trans (a f hf),
             fun a f hf => (h f hf).trans (a f hf)⟩
    unfold reqC
    congr 1

theorem reqC_round (r : ℕ) (i : Fin M) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w →
    reqC L R fire (r+1) i u = reqC L R fire (r+1) i w := by
  rw [reqC_eq_iff,reqC_eq_iff]
  exact fun h f hf => h f fun t ht => hf t (Nat.lt_succ_of_lt ht)

theorem reqC_time (r : ℕ) (i j : Fin M) (hle : i ≤ j) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w →
    reqC L R fire r j u = reqC L R fire r j w := by
  rw [reqC_eq_iff,reqC_eq_iff]
  exact fun h f hf => h f fun t ht k hk => hf t ht k (hk.trans hle)

theorem reqC_fire (t : Fin T) (i : Fin M) (hf : fire t i) :
    reqC L R fire (t.val+1) i (L i) = reqC L R fire (t.val+1) i (R i) := by
  rw [reqC_eq_iff]
  exact fun _ h => h t (Nat.lt_succ_self _) i le_rfl hf

theorem reqC_congr (fire' : Fin T → Fin M → Prop) (r : ℕ)
    (same : ∀ t : Fin T, t.val < r → ∀ i, fire t i ↔ fire' t i) :
    reqC L R fire r = reqC L R fire' r := by
  funext i u
  have eq : joinedBy L R fire r i u = joinedBy L R fire' r i u := by
    funext z
    apply propext
    exact ⟨fun h f hf => h f fun t ht j hj hj' => hf t ht j hj ((same t ht j).mp hj'),
           fun h f hf => h f fun t ht j hj hj' => hf t ht j hj ((same t ht j).mpr hj')⟩
  unfold reqC
  congr 1

end XYSort
end

-- Solutions.Adaptive
section
namespace XYSort
open Finset
variable {T : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
/-- A test may depend arbitrarily on earlier rounds. Exchanging its current
coordinate with a fresh symbol leaves the bad set unchanged. -/
theorem adaptive_bound (Bad : Fin T → (Fin T → Ω) → Finset Ω) (ε : ℝ)
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → Bad t x = Bad t y)
    (bound : ∀ t x, ((Bad t x).card : ℝ) ≤ ε * Fintype.card Ω) :
    ((univ.filter (fun x : Fin T → Ω => ∃ t, x t ∈ Bad t x)).card : ℝ) ≤
      (T:ℝ)*ε*Fintype.card (Fin T → Ω) := by
  let B := fun t : Fin T => univ.filter (fun x : Fin T → Ω => x t ∈ Bad t x)
  have one (t : Fin T) : ((B t).card : ℝ) ≤ ε * Fintype.card (Fin T → Ω) := by
    let swap : ((Fin T → Ω) × Ω) → (Fin T → Ω) × Ω :=
      fun z => (Function.update z.1 t z.2, z.1 t)
    have inv : ∀ z, swap (swap z) = z := by
      rintro ⟨x,u⟩
      simp [swap]
    let f := fun z : (Fin T → Ω) × Ω => if z.1 t ∈ Bad t z.1 then (1:ℝ) else 0
    have eq : ∑ z, f z = ∑ z, f (swap z) := by
      exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun z _ => inv z) (fun z _ => inv z) (fun z _ => by rw [inv])
    have same (x : Fin T → Ω) (u : Ω) :
        Bad t (Function.update x t u) = Bad t x :=
      past _ _ _ (fun i hi => Function.update_of_ne hi.ne _ _)
    have lhs : ∑ z, f z = (Fintype.card Ω:ℝ) * (B t).card := by
      rw [Fintype.sum_prod_type]
      rw [sum_comm]
      simp [f,B]
    have rhs : (∑ z, f (swap z)) = ∑ x, ((Bad t x).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [f,swap,same]
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card Ω by exact_mod_cast Fintype.card_pos)).mp
    rw [← lhs,eq,rhs]
    calc
      _ ≤ ∑ _x : Fin T → Ω, ε * (Fintype.card Ω:ℝ) := sum_le_sum (fun x _ => bound t x)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
  have sub : univ.filter (fun x : Fin T → Ω => ∃ t, x t ∈ Bad t x) ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨t,h⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  calc
    _ ≤ ((∑ t, (B t).card : ℕ):ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _t : Fin T, ε * Fintype.card (Fin T → Ω) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun t _ => one t
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end XYSort
end

-- Solutions.AdaptiveGroups
section
namespace XYSort
open Finset
variable {T : ℕ} {Ω G : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype G]
/-- A union bound for a fixed index set of groups. Both membership of the
groups and the test for a hit may be chosen using all past observations. -/
theorem adaptive_groups (Bad : Fin T → (Fin T → Ω) → G → Finset Ω) (ε : ℝ)
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → Bad t x = Bad t y)
    (bound : ∀ t x g, ((Bad t x g).card : ℝ) ≤ ε * Fintype.card Ω) :
    ((univ.filter (fun x : Fin T → Ω => ∃ t g, x t ∈ Bad t x g)).card : ℝ) ≤
      (T:ℝ)*(Fintype.card G*ε)*Fintype.card (Fin T → Ω) := by
  let B := fun t x => univ.biUnion (Bad t x)
  have stable (t : Fin T) (x y : Fin T → Ω) (h : ∀ i, i < t → x i = y i) :
      B t x = B t y := congrArg (univ.biUnion ·) (past t x y h)
  have small (t : Fin T) (x : Fin T → Ω) :
      ((B t x).card : ℝ) ≤ Fintype.card G * ε * Fintype.card Ω := by
    calc
      _ ≤ ((∑ g, (Bad t x g).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _g : G, ε * Fintype.card Ω := by
        rw [Nat.cast_sum]
        exact sum_le_sum (fun g _ => bound t x g)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  simpa [B] using adaptive_bound B (Fintype.card G * ε) stable small

end XYSort
end

-- Solutions.AdaptiveHit
section
namespace XYSort
open Finset
theorem adaptive_hit {n d ℓ T b r : ℕ} [NeZero d] {K : Type} [Fintype K]
    (G : Fin T → (Fin T → Fin ℓ → SubsetTape n d) → K → Finset (Fin n × Fin n))
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → G t x = G t y)
    (hb : 0 < b)
    (hl : ∀ t x g, (G t x g).card = b → ∀ i, ((G t x g).filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ t x g, (G t x g).card = b → ∀ i, ((G t x g).filter (fun e => e.2 = i)).card ≤ 2*r) :
    ((univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d =>
      ∃ t g, (G t x g).card = b ∧ ∀ i, noHit (G t x g) (x t i))).card : ℝ) ≤
      (T:ℝ) * (Fintype.card K * (((d:ℝ)^2 + 4*r*d) / b)^ℓ) *
        Fintype.card (Fin T → Fin ℓ → SubsetTape n d) := by
  let B := fun E : Finset (Fin n × Fin n) =>
    univ.filter (fun y : Fin ℓ → SubsetTape n d => E.card = b ∧ ∀ i, noHit E (y i))
  let Bad := fun t x g => B (G t x g)
  have he (x : Fin T → Fin ℓ → SubsetTape n d) (t : Fin T) (g : K) :
      ((G t x g).card = b ∧ ∀ i, noHit (G t x g) (x t i)) ↔ x t ∈ Bad t x g := by simp [Bad,B]
  simp_rw [he]
  refine adaptive_groups Bad _ ?_ ?_
  · intro t x y h
    simp only [Bad, past t x y h]
  intro t x g
  by_cases h : (G t x g).card = b
  · have hp : 0 < (Fintype.card (Fin ℓ → SubsetTape n d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have bound := hit_bound_repeated (d := d) (G t x g) (h.symm ▸ hb)
      (hl t x g h) (hr t x g h) ℓ
    rw [h] at bound
    simpa only [Bad,B,h,true_and] using (div_le_iff₀ hp).mp bound
  · have empty : Bad t x g = ∅ := by simp [Bad,B,h]
    rw [empty,card_empty,Nat.cast_zero]
    positivity

end XYSort
end

-- Solutions.LightGrowth
section
namespace XYSort
open Finset
variable {M n v q r b T ℓ d : ℕ} [NeZero d]
noncomputable def unjoined (L R : Fin M → Fin v) (idx : Fin M → IndexPair n)
    (X : LightTape n d T ℓ) :=
  univ.filter fun i => reqC L R (fires idx X) T i (L i) ≠ reqC L R (fires idx X) T i (R i)

/-- One set of shared random subsets serves every matching and direction. The graph
at round t is the graph on requests with a witness in a strictly earlier round. -/
theorem light_growth (L R : Fin M → Fin v) (tag : Fin M → Fin q) (idx : Fin M → IndexPair n)
    (hl : Light tag L R idx r)
    (matchidx : ∀ i j, tag i = tag j → idx i = idx j → i = j)
    (hT : 2 * Nat.log 2 v < T) (hb : 0 < b) :
    ∃ B : Finset (LightTape n d T ℓ),
      (B.card : ℝ) ≤ (T:ℝ) * (((q*v*(Nat.log 2 v + 1):ℕ):ℝ) *
        (((d:ℝ)^2 + 4*r*d)/b)^ℓ) * Fintype.card (LightTape n d T ℓ) ∧
      ∀ X ∉ B, (unjoined L R idx X).card ≤ T * (q*v*(Nat.log 2 v + 1)*b) := by
  classical
  let K := ↥(reqKeys v q)
  let C := fun X : LightTape n d T ℓ => reqC L R (fires idx X)
  let G := fun (t : Fin T) X (g : K) => requestEdges (C X) L R tag idx t.val b g.val
  have past : ∀ t x y, (∀ i, i < t → x i = y i) → G t x = G t y := by
    intro t x y eq
    have he : C x t.val = C y t.val := by
      apply reqC_congr
      intro i hi j
      simp only [fires,eq i hi]
    funext g
    simp only [G,requestEdges,reqGroup,he]
  have h := adaptive_hit (r := r) G past hb
    (fun t x g _ => request_degree (C x) L R tag idx t.val b g.val Prod.fst hl.1 hl.2.1)
    (fun t x g _ => request_degree (C x) L R tag idx t.val b g.val Prod.snd hl.2.2.1 hl.2.2.2)
  have hK : Fintype.card K = q*v*(Nat.log 2 v+1) := by
    apply (Fintype.card_coe (reqKeys v q)).trans
    simp [reqKeys,card_product,mul_assoc]
  rw [hK] at h
  refine ⟨_, h, ?_⟩
  intro X hgood
  apply growth_bound (C X) L R tag (fun t _ => reqC_round _ _ _ t)
    (fun t _ => reqC_time _ _ _ t) hT
  intro a ha g hg hs
  by_contra no
  apply hgood
  refine mem_filter.mpr ⟨mem_univ _,⟨a,ha⟩,⟨g,hg⟩,request_card (C X) L R tag idx a b g matchidx hs,?_⟩
  intro j e he both
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact no ⟨i,hi,reqC_fire L R (fires idx X) ⟨a,ha⟩ i ⟨j,both⟩⟩

end XYSort
end

-- Solutions.AdaptiveNumeric
section
namespace XYSort
open Filter
theorem adaptive_numeric {n d b r H T G : ℕ} (hn : 0 < n) (hH : 2^18 ≤ H)
    (hd : d^2*H^4 ≤ n) (hr : r^2 ≤ 4*n) (hb : n ≤ b*H) (hg : T*G ≤ n^5) :
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9 := by
  have Hp : 0 < H := by omega
  have bp : 0 < b := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hn hb)
  have h1 : d^2*H^2 ≤ n := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Hp (by decide))).trans hd
  have h2 : r*d*H^2 ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    calc
      _ = r^2*(d^2*H^4) := by ring
      _ ≤ (4*n)*n := Nat.mul_le_mul hr hd
      _ = _ := by ring
  have h3 : (d^2+4*r*d)*H^2 ≤ 9*(b*H) := by
    nlinarith only [h1,h2,hb]
  have h4 : (d^2+4*r*d)*2^14 ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ Hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 9 by decide)
    calc
      _ = (d^2+4*r*d)*H*(9*2^14) := by ring
      _ ≤ (d^2+4*r*d)*H*H := Nat.mul_le_mul_left _ (by omega)
      _ = (d^2+4*r*d)*H^2 := by ring
      _ ≤ 9*(b*H) := h3
      _ = _ := by ring
  have hp : ((d:ℝ)^2 + 4*r*d)/b ≤ 1/(2:ℝ)^14 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h4
  have he : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2^(ell n) from (by omega : n ≤ 2*n).trans
      (Nat.le_pow_clog (by decide) _))
  have p : (((d:ℝ)^2 + 4*r*d)/b)^(ell n) ≤ 1/(n:ℝ)^14 := by
    calc
      _ ≤ (1/(2:ℝ)^14)^ell n := pow_le_pow_left₀ (by positivity) hp _
      _ = 1/((2:ℝ)^ell n)^14 := by rw [div_pow,one_pow,← pow_mul,mul_comm, pow_mul]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he _)
  rw [← mul_assoc]
  calc
    _ ≤ (n:ℝ)^5 * (1/(n:ℝ)^14) := mul_le_mul (by exact_mod_cast hg) p (by positivity) (by positivity)
    _ = _ := by field_simp

theorem adaptive_numeric_eventually_of_pow (p : ℕ) (hp : p ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ d b r H T G : ℕ,
    n ≤ H^p → d^2*H^4 ≤ n → r^2 ≤ 4*n → n ≤ b*H → T*G ≤ n^5 →
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9 := by
  filter_upwards [eventually_ge_atTop ((2^18:ℕ)^p)] with n hn
  intro d b r H T G hH
  apply adaptive_numeric (lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (show 0 < 2 by decide))) hn)
  exact (Nat.pow_le_pow_iff_left hp).mp (hn.trans hH)

theorem adaptive_numeric_eventually : ∀ᶠ n : ℕ in atTop, ∀ d b r H T G : ℕ,
    n ≤ H^1000 → d^2*H^4 ≤ n → r^2 ≤ 4*n → n ≤ b*H → T*G ≤ n^5 →
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9  := adaptive_numeric_eventually_of_pow 1000 (by decide)

end XYSort
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

theorem round_budget {n q : ℕ} (hn : 32 ≤ n) (hq : q ≤ n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)) ≤ n^5 := by
  have pow : ∀ k : ℕ, 1 ≤ k → 2*k ≤ 2^k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h : ell n ≤ n := Nat.clog_le_of_le_pow (pow n (by omega))
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have ht : 2 * Nat.clog 2 (4*n) + 1 ≤ 3*n := by omega
  have ha : Nat.log 2 (4*n)+1 ≤ 2*n := by omega
  calc
    _ ≤ (3*n) * (n * (4*n) * (2*n)) := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) ha)
    _ = 24*n^4 := by ring
    _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem round_exception {n q H b : ℕ} (hn : 0 < n) (hH : 0 < H) (hb : b*H ≤ 2*n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)*b) ≤
    120 * q * (ell n)^2 * n^2 / H := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have ht : 2 * Nat.clog 2 (4*n) + 1 ≤ 5*ell n := by omega
  have ha : Nat.log 2 (4*n)+1 ≤ 3*ell n := by omega
  apply (Nat.le_div_iff_mul_le hH).mpr
  rw [mul_assoc, mul_assoc _ b H]
  calc
    _ ≤ (5 * ell n) * (q*(4*n)*(3*ell n)*(2*n)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    _ = _ := by ring

theorem round_ceil {n q H : ℕ} (hn : 0 < n) (hH : 0 < H) (hle : H ≤ n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)*((n+H-1)/H)) ≤
    120 * q * (ell n)^2 * n^2 / H := by
  apply round_exception hn hH
  exact (Nat.div_mul_le_self _ _).trans (by omega)

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightDen_range {n H : ℕ} (hH : 0 < H) (h : H^4 ≤ n) :
    (lightDen n H)^2 * H^4 ≤ n ∧ n < 4 * (lightDen n H)^2 * H^4 := by
  have hp : 0 < H^4 := by positivity
  have hq : 0 < n / H^4 := Nat.div_pos h hp
  have eq : (lightDen n H)^2 = 4^Nat.log 4 (n / H^4) := by
    unfold lightDen
    rw [← pow_mul,mul_comm,pow_mul]
    rfl
  rw [eq]
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 hq.ne')
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / H^4)
    rw [pow_succ 4, mul_comm _ 4] at hlt
    exact lt_of_not_ge (fun he => hlt.not_ge ((Nat.le_div_iff_mul_le hp).mpr he))

theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Indegree
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_upper_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp ((if p w then 1 else 0 : ℝ)/2)) ≤
    Real.exp (((univ.filter p).card : ℝ) / Fintype.card Ω) * Fintype.card Ω := by
  have h1 : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at h
    have h' : 1/2 ≤ (Real.exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 1/2) (Real.exp_pos _)] at h'
    simpa using h'
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 + (if p w then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (((univ.filter p).card : ℝ) / Fintype.card Ω + 1) * Fintype.card Ω := by
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_upper_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : (∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) ≤ μ) :
    ((univ.filter (fun x : Fin s → Ω => k ≤ (univ.filter (fun i => bad i (x i))).card)).card : ℝ) ≤
      Real.exp (μ - (k:ℝ)/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => k ≤ S x)
  let f := fun i w => Real.exp ((if bad i w then 1 else 0 : ℝ)/2)
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp ((S x : ℝ)/2) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum]
    simp_rw [div_eq_mul_inv, ← sum_mul, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp ((S x : ℝ)/2)) ≤
      Real.exp μ * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (q i) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_upper_moment (bad i)
      _ = Real.exp (∑ i, q i) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ) (Nat.cast_nonneg _)
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h : (k:ℝ) ≤ S x := Nat.cast_le.mpr (mem_filter.mp hx).2
      linarith
    _ ≤ ∑ x : Fin s → Ω, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sub_eq_add_neg, add_comm μ, ← mul_sum, Real.exp_add, mul_assoc, neg_div]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

end XYSort
end

-- Solutions.SubsetVolume
section
namespace XYSort
open Finset
variable {n d T ℓ : ℕ} [NeZero d]
private abbrev Coord (T ℓ n : ℕ) := Fin T × Fin ℓ × Bool × Fin n

private def tapeEquiv (n d T ℓ : ℕ) :
    (Fin T → Fin ℓ → SubsetTape n d) ≃ (Coord T ℓ n → Fin d) where
  toFun x z := if z.2.2.1 then (x z.1 z.2.1).2 z.2.2.2 else (x z.1 z.2.1).1 z.2.2.2
  invFun y t i := (fun j => y (t,i,false,j),fun j => y (t,i,true,j))
  left_inv x := rfl
  right_inv y := by
    funext z
    rcases z with ⟨t,i,b,j⟩
    cases b <;> rfl

private noncomputable def flatten (n d T ℓ : ℕ) :
    (Fin T → Fin ℓ → SubsetTape n d) ≃ (Fin (Fintype.card (Coord T ℓ n)) → Fin d) :=
  (tapeEquiv n d T ℓ).trans ((Fintype.equivFin (Coord T ℓ n)).arrowCongr (Equiv.refl (Fin d)))

private theorem count_flat (x : Fin T → Fin ℓ → SubsetTape n d) :
    selection_size x =
    (univ.filter fun i => flatten n d T ℓ x i = 0).card := by
  rw [card_filter]
  rw [← Equiv.sum_comp (Fintype.equivFin (Coord T ℓ n))]
  simp only [flatten, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  simp only [Coord, Fintype.sum_prod_type, Fintype.sum_bool, tapeEquiv, Equiv.coe_fn_mk,
    Bool.false_eq_true, if_false, if_true,selection_size,sampleSize,card_filter]
  simp [add_comm]

theorem selection_tail (n d T ℓ k : ℕ) [NeZero d] :
    ((univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d => k ≤ selection_size x)).card : ℝ) ≤
      Real.exp (2*(T:ℝ)*ℓ*n/d - (k:ℝ)/2) * Fintype.card (Fin T → Fin ℓ → SubsetTape n d) := by
  let s := Fintype.card (Coord T ℓ n)
  let test := fun (_ : Fin s) (j : Fin d) => j = 0
  have mean : (∑ i : Fin s, ((univ.filter (test i)).card:ℝ) / Fintype.card (Fin d)) ≤
      2*(T:ℝ)*ℓ*n/d := by
    have one (i : Fin s) : univ.filter (test i) = {0} := by ext j; simp [test]
    simp [one,s,Coord,Fintype.card_prod]
    exact le_of_eq (by ring)
  have h := comparison_upper_tail test k _ mean
  let e := flatten n d T ℓ
  have eq : (univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d => k ≤ selection_size x)).card =
      (univ.filter (fun y : Fin s → Fin d => k ≤ (univ.filter fun i => test i (y i)).card)).card := by
    rw [card_filter,card_filter,← Equiv.sum_comp e]
    simp_rw [count_flat,test,e]
    congr!
  rw [eq,Fintype.card_congr e]
  exact h

theorem selection_bound {r H : ℕ} (hn : 0 < n) (hT : 0 < T)
    (hH : 0 < H) (hr : n ≤ r^2) (hd : n ≤ 4*d^2*H^4) :
    ((univ.filter (fun x : Fin T → Fin (ell n) → SubsetTape n d =>
      32*T*ell n*r*H^2 ≤ selection_size x)).card : ℝ) ≤
      1/(n:ℝ)^10 * Fintype.card (Fin T → Fin (ell n) → SubsetTape n d) := by
  apply (selection_tail n d T (ell n) _).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have nr : n ≤ 2*r*d*H^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    calc
      _ = n*n := by ring
      _ ≤ r^2 * (4*d^2*H^4) := Nat.mul_le_mul hr hd
      _ = _ := by ring
  have nr' : (n:ℝ) ≤ 2*r*d*H^2 := by exact_mod_cast nr
  have dn : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have vol : 2*(T:ℝ)*ell n*n/d ≤ 4*T*ell n*r*H^2 := by
    rw [div_le_iff₀ dn]
    linarith only [mul_le_mul_of_nonneg_left nr' (show 0 ≤ 2*(T:ℝ)*ell n by positivity)]
  have pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr; omega)
  have lower : ell n ≤ T*ell n*r*H^2 := by
    calc
      _ ≤ T*ell n := Nat.le_mul_of_pos_left _ hT
      _ ≤ T*ell n*r := Nat.le_mul_of_pos_right _ pos
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have lower' : (ell n : ℝ) ≤ T*(ell n : ℝ)*r*H^2 := by exact_mod_cast lower
  have hn' : (n:ℝ) ≤ 2^ell n := by
    exact_mod_cast ((show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _))
  have logb : Real.log (n:ℝ) ≤ ell n := by
    apply (Real.log_le_log (by positivity) hn').trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2
  rw [one_div,← Real.exp_log (pow_pos (show (0:ℝ)<n by positivity) 10),← Real.exp_neg,
    Real.exp_le_exp,Real.log_pow]
  push_cast
  linarith only [vol,lower',logb,Nat.cast_nonneg (α := ℝ) (ell n)]

end XYSort
end

-- Solutions.LightRounds
section
namespace XYSort
open Finset Filter
private theorem ceil_spec {n H : ℕ} (hn : 0 < n) (hH : 0 < H) :
    0 < (n+H-1)/H ∧ n ≤ (n+H-1)/H*H := by
  have rem := Nat.mod_lt (n+H-1) hH
  have eq := Nat.mod_add_div (n+H-1) H
  rw [Nat.mul_comm H] at eq
  exact ⟨Nat.div_pos (by omega) hH,by omega⟩

theorem light_rounds :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
      ∀ (L R : Fin M → Fin (4*n)) (tag : Fin M → Fin q) (idx : Fin M → IndexPair n),
      Light tag L R idx (lightR n) →
      (∀ i j, tag i = tag j → idx i = idx j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) ≤ 1/(n:ℝ)^9 * Fintype.card (RoundTape n) ∧
        ∀ X ∉ B, (unjoined L R idx X).card ≤ groupLoss n q := by
  filter_upwards [eventually_ge_atTop 32, adaptive_numeric_eventually] with n hn hnum
  intro M q hq L R tag idx hl hidx
  have np : 0 < n := by omega
  obtain ⟨hH,hnH,_,h4⟩ := rootCeil_bounds (p := 1000) (n := n) (by omega) (by decide)
  change 0 < Hpar n at hH
  change (Hpar n)^4 ≤ n at h4
  change n ≤ (Hpar n)^1000 at hnH
  have le : Hpar n ≤ n := le_trans (by simpa using Nat.pow_le_pow_right hH (by decide : 1 ≤ 4)) h4
  have hd := (lightDen_range hH h4).1
  have hr := (lightR_range np).2.2
  obtain ⟨hb,hb'⟩ := ceil_spec np hH
  have ht : 2 * Nat.log 2 (4*n) < roundCount n :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.log_le_clog _ _))
  obtain ⟨B,prob,good⟩ := light_growth (d := lightDen n (Hpar n)) (ℓ := ell n)
    L R tag idx hl hidx ht hb
  have nr := hnum _ _ _ (Hpar n) _ _ hnH hd hr hb' (round_budget hn hq)
  exact ⟨B,prob.trans (mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg _)),
    fun X hx => (good X hx).trans (round_ceil np hH le)⟩

theorem round_volume {n : ℕ} (hn : 16 ≤ n) :
    ((univ.filter (fun X : RoundTape n =>
      32*roundCount n*ell n*lightR n*(Hpar n)^2 ≤ selection_size X)).card : ℝ) ≤
      1/(n:ℝ)^10 * Fintype.card (RoundTape n) := by
  obtain ⟨hH,_,_,h4⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have np : 0 < n := by omega
  exact selection_bound np (Nat.succ_pos _) hH (lightR_range np).1 (lightDen_range hH h4).2.le

end XYSort
end

-- Solutions.Repeated
section
namespace XYSort
open Finset
variable {V : Type} {r T : ℕ}
noncomputable def freshCount (R : ℕ → Setoid V) (E : ℕ → Fin r → V × V) (T : ℕ) : ℕ := by
  classical
  exact ((range T).filter (fun t => FreshBatch (R t) (E t))).card

variable [Fintype V]
private noncomputable def blockOf_xyRepeated (R : Setoid V) (v : V) : Finset V := by
  classical
  exact univ.filter (R.r v)

private theorem inBlock (R : Setoid V) (v x : V) :
    x ∈ blockOf_xyRepeated R v ↔ R.r v x := by
  classical
  simp [blockOf_xyRepeated]

private noncomputable def depthOf (R : Setoid V) (v : V) : ℕ :=
  Nat.log 2 (blockOf_xyRepeated R v).card

private noncomputable def gain (R S : Setoid V) (v : V) : ℕ :=
  depthOf S v - depthOf R v

private theorem depth_mono {R S : Setoid V} (grow : R ≤ S) (v : V) :
    depthOf R v ≤ depthOf S v := by
  apply Nat.log_monotone
  apply card_le_card
  exact fun x hx => (inBlock S v x).mpr (grow ((inBlock R v x).mp hx))

variable [DecidableEq V]
private theorem mark_small {R S : Setoid V} (grow : R ≤ S) (v w : V)
    (apart : ¬ R.r v w) (join : S.r v w)
    (small : (blockOf_xyRepeated R v).card ≤ (blockOf_xyRepeated R w).card) :
    1 ≤ gain R S v := by
  have hd : Disjoint (blockOf_xyRepeated R v) (blockOf_xyRepeated R w) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact apart (R.iseqv.trans ((inBlock R v x).mp hx)
      (R.iseqv.symm ((inBlock R w x).mp hy)))
  have hsub : blockOf_xyRepeated R v ∪ blockOf_xyRepeated R w ⊆ blockOf_xyRepeated S v := by
    intro x hx
    apply (inBlock S v x).mpr
    rcases mem_union.mp hx with hv | hw
    · exact grow ((inBlock R v x).mp hv)
    · exact S.iseqv.trans join (grow ((inBlock R w x).mp hw))
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  have hmul : (blockOf_xyRepeated R v).card * 2 ≤ (blockOf_xyRepeated S v).card := by omega
  have hp : 0 < (blockOf_xyRepeated R v).card :=
    card_pos.mpr ⟨v, (inBlock R v v).mpr (R.iseqv.refl v)⟩
  have hl := Nat.log_mono_right (b := 2) hmul
  rw [Nat.log_mul_base (by decide) hp.ne'] at hl
  unfold gain depthOf
  omega

private theorem regroup_gain (g : V → ℕ) (f : Fin r → V) :
    (∑ i, g (f i)) = ∑ v, (univ.filter (fun i => f i = v)).card * g v := by
  rw [← sum_fiberwise univ f (fun i => g (f i))]
  apply sum_congr rfl
  intro v _
  exact sum_const_nat (fun i hi => congrArg g (mem_filter.mp hi).2)

private theorem batch_step {R S : Setoid V} (grow : R ≤ S) (E : Fin r → V × V)
    (fresh : FreshBatch R E) (join : ∀ i, S.r (E i).1 (E i).2)
    (deg : ∀ v, (univ.filter (fun i => (E i).1 = v)).card +
      (univ.filter (fun i => (E i).2 = v)).card ≤ 2) :
    r ≤ 2 * ∑ v, gain R S v := by
  have step (i : Fin r) : 1 ≤ gain R S (E i).1 + gain R S (E i).2 := by
    rcases le_total (blockOf_xyRepeated R (E i).1).card (blockOf_xyRepeated R (E i).2).card with h | h
    · have := mark_small grow _ _ (fresh i) (join i) h
      omega
    · have := mark_small grow (E i).2 (E i).1 (fun he => fresh i (R.iseqv.symm he))
        (S.iseqv.symm (join i)) h
      omega
  calc
    r = ∑ _i : Fin r, (1 : ℕ) := by simp
    _ ≤ ∑ i, (gain R S (E i).1 + gain R S (E i).2) := sum_le_sum (fun i _ => step i)
    _ ≤ _ := by
      rw [sum_add_distrib, regroup_gain _ (fun i => (E i).1),
        regroup_gain _ (fun i => (E i).2), ← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro v _
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (deg v)

/-- Section 4.3. Every batch needing a new variable doubles the smaller
component at each edge. Each vertex receives at most two such charges in
one batch. The argument allows arbitrary additional mergers. -/
theorem repeated_bound (R : ℕ → Setoid V) (E : ℕ → Fin r → V × V)
    (grow : ∀ t < T, R t ≤ R (t+1))
    (join : ∀ t < T, FreshBatch (R t) (E t) → ∀ i, (R (t+1)).r (E t i).1 (E t i).2)
    (deg : ∀ t < T, ∀ v, (univ.filter (fun i => (E t i).1 = v)).card +
      (univ.filter (fun i => (E t i).2 = v)).card ≤ 2) :
    freshCount R E T * r ≤ 2 * Fintype.card V * Nat.log 2 (Fintype.card V) := by
  classical
  have prefixBound (u : ℕ) (hu : u ≤ T) :
      freshCount R E u * r ≤ 2 * ∑ v, depthOf (R u) v := by
    induction u with
    | zero => simp [freshCount]
    | succ u ih =>
      have lt : u < T := hu
      have hg := grow u lt
      have old := ih lt.le
      have eq : (∑ v, depthOf (R u) v) + (∑ v, gain (R u) (R (u+1)) v) =
          ∑ v, depthOf (R (u+1)) v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => Nat.add_sub_of_le (depth_mono hg v)
      by_cases fresh : FreshBatch (R u) (E u)
      · have step := batch_step hg _ fresh (join u lt fresh) (deg u lt)
        have inc : freshCount R E (u+1) = freshCount R E u + 1 := by
          simp [freshCount, range_add_one, filter_insert, fresh]
        rw [inc, Nat.succ_mul]
        omega
      · have same : freshCount R E (u+1) = freshCount R E u := by
          simp [freshCount, range_add_one, filter_insert, fresh]
        rw [same]
        omega
  apply (prefixBound T le_rfl).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _v : V, Nat.log 2 (Fintype.card V) :=
      sum_le_sum (fun v _ => Nat.log_mono_right (card_le_univ (blockOf_xyRepeated (R T) v)))
    _ = _ := by simp

end XYSort
namespace XYSort
open Finset
variable {n T r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
private theorem complementary_inj (b : Bool) (P : Fin r → Fin n × Fin n)
    (distinct : Function.Injective P) (fixed : ∀ i j, pairCoord b (P i) = pairCoord b (P j))
    (label : Fin n → V) (injective : Function.Injective label) :
    Function.Injective (fun i => label (pairCoord (!b) (P i))) := by
  intro i j h
  apply distinct
  have h1 := fixed i j
  have h2 := injective h
  cases b <;> simp only [pairCoord, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] at h1 h2
  · exact Prod.ext h2 h1
  · exact Prod.ext h1 h2

omit [Fintype V] in
private theorem once_per_endpoint (f : Fin r → V) (hi : Function.Injective f) (v : V) :
    (univ.filter fun i => f i = v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi' j hj'
  exact hi ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm)

omit [Fintype V] in
theorem complement_degree (P Q : Fin r → Fin n × Fin n) (b c : Bool)
    (left right : Fin n → V) (hl : Function.Injective left) (hr : Function.Injective right)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hp : ∀ i j, pairCoord b (P i) = pairCoord b (P j))
    (hq : ∀ i j, pairCoord c (Q i) = pairCoord c (Q j)) (v : V) :
    let E := complementBatch P Q b c left right
    (univ.filter (fun i => (E i).1 = v)).card + (univ.filter (fun i => (E i).2 = v)).card ≤ 2 :=
  Nat.add_le_add (once_per_endpoint _ (complementary_inj b P hP hp left hl) v)
    (once_per_endpoint _ (complementary_inj c Q hQ hq right hr) v)

end XYSort
end

-- Solutions.LightComparisons
section
namespace XYSort
open Finset
variable {M n q r : ℕ}
def LightComparisons (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (r : ℕ) :=
  ∀ i b c, (univ.filter fun j => j ≤ i ∧ tag j = tag i ∧
    pairCoord b (P j) = pairCoord b (P i) ∧ pairCoord c (Q j) = pairCoord c (Q i)).card < r

theorem LightComparisons.swap {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
    (h : LightComparisons tag P Q r) : LightComparisons tag Q P r := by
  intro i b c
  refine lt_of_le_of_lt (card_le_card ?_) (h i c b)
  intro j hj
  obtain ⟨hj,hle,ht,hq,hp⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hle,ht,hp,hq⟩

theorem LightComparisons.request {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
    (h : LightComparisons tag P Q r) (L R : Fin M → Fin (4*n))
    (hL : ∀ i j, L i = L j ↔ (Q i).1 = (Q j).1)
    (hR : ∀ i j, R i = R j ↔ (Q i).2 = (Q j).2) : Light tag L R P r := by
  have sub (b c : Bool) (V : Fin M → Fin (4*n))
      (hv : ∀ i j, V i = V j ↔ pairCoord c (Q i) = pairCoord c (Q j)) :
      lightAt tag V P (pairCoord b) r := by
    intro i
    refine lt_of_le_of_lt (card_le_card ?_) (h i b c)
    intro j hj
    obtain ⟨hj,hle⟩ := mem_filter.mp hj
    obtain ⟨hj,ht,hv',hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hle,ht,hp,(hv j i).mp hv'⟩
  exact ⟨sub true true L hL,sub true false R hR,sub false true L hL,sub false false R hR⟩

/-- Passing to the chronological subsequence of light rows cannot increase
the number of preceding occurrences of any one of their four cross pairs. -/
theorem light_subsequence {m : ℕ} (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (e : Fin m → Fin M) (he : Monotone e) (hi : Function.Injective e)
    (hl : ∀ i b c, (univ.filter fun j => j ≤ e i ∧ tag j = tag (e i) ∧
       pairCoord b (P j) = pairCoord b (P (e i)) ∧
       pairCoord c (Q j) = pairCoord c (Q (e i))).card < r) :
    LightComparisons (tag ∘ e) (P ∘ e) (Q ∘ e) r := by
  intro i b c
  rw [← card_image_of_injective _ hi]
  refine lt_of_le_of_lt (card_le_card ?_) (hl i b c)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨_,hle,h⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_univ _,he hle,h⟩

end XYSort
end

-- Solutions.Signed
section
namespace XYSort.Signed
variable {n M : ℕ}
/-- Vertices are signed copies of positions in the X and Y lists.
A true sign means negative. A true list indicator means Y. -/
noncomputable def encode (n : ℕ) : Vertex n ≃ Fin (4*n) :=
  Fintype.equivOfCardEq (by simp [Vertex,Input,Fintype.card_prod]; omega)

theorem opp_inv : Function.Involutive (opp (n := n)) := by
  intro v
  simp [opp]

noncomputable def L (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :=
  encode n (neg,false,(A i).1)

noncomputable def R (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :=
  encode n (!neg,true,(A i).2)

theorem L_inj (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) :
    L neg A i = L neg A j ↔ (A i).1 = (A j).1 := by simp [L]

theorem R_inj (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) :
    R neg A i = R neg A j ↔ (A i).2 = (A j).2 := by simp [R]

end XYSort.Signed
end

-- Solutions.Claim42
section
namespace XYSort
open Finset Filter Signed
variable {n M q : ℕ}
noncomputable def lightExceptions (P Q : Fin M → IndexPair n) (X : RoundTape n) :=
  unjoined (L true Q) (R true Q) P X ∪ unjoined (L false P) (R false P) Q X

/-- The two match directions share all their randomness. Each exceptional
comparison is charged to one of the two unjoined requests. -/
theorem claim42 :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
    ∀ (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n),
      LightComparisons tag P Q (lightR n) →
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, selection_size X < volumeLimit n ∧
          (lightExceptions P Q X).card ≤ 2 * groupLoss n q := by
  classical
  filter_upwards [light_rounds,eventually_ge_atTop 16] with n rounds hn
  intro M q hq tag P Q hl hp hq'
  obtain ⟨A,hA,okA⟩ := rounds M q hq _ _ tag P
    (hl.request _ _ (L_inj true Q) (R_inj true Q)) hp
  obtain ⟨B,hB,okB⟩ := rounds M q hq _ _ tag Q
    (hl.swap.request _ _ (L_inj false P) (R_inj false P)) hq'
  let D := univ.filter (fun X : RoundTape n => volumeLimit n ≤ selection_size X)
  refine ⟨A ∪ B ∪ D,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    have bc : (D.card : ℝ) ≤ 1/(n:ℝ)^9 * Fintype.card (RoundTape n) := by
      apply (round_volume hn).trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn' (by decide))
    have h := (card_union_le (A ∪ B) D).trans (Nat.add_le_add_right (card_union_le A B) _)
    have bound := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_add,Nat.cast_add] at bound
    apply bound.trans
    apply (add_le_add (add_le_add hA hB) bc).trans
    exact le_of_eq (by ring)
  · intro X hx
    simp only [mem_union,not_or, D,mem_filter,mem_univ,true_and,not_le] at hx
    rw [two_mul]
    exact ⟨hx.2,(card_union_le _ _).trans (Nat.add_le_add (okA X hx.1.1) (okB X hx.1.2))⟩

end XYSort
end

-- Solutions.RequestForest
section
namespace XYSort
variable {v M T : ℕ} {V : Type}
variable (L R : Fin M → Fin v) (fire : Fin T → Fin M → Prop)
/-- Every map equal on the fired edges is constant on the resulting classes.
A two-valued separating map suffices to reduce arbitrary codomains to Fin v. -/
theorem reqC_respects {r : ℕ} {i : Fin M} {u w : Fin v}
    (h : reqC L R fire r i u = reqC L R fire r i w)
    (f : Fin v → V)
    (hf : ∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) :
    f u = f w := by
  classical
  by_contra ne
  let g := fun a : V => if a = f u then u else w
  have eq := (reqC_eq_iff L R fire r i u w).mp h (g ∘ f)
    (fun t ht j hj fired => congrArg g (hf t ht j hj fired))
  have uw : u = w := by simpa [Function.comp_apply,g,Ne.symm ne] using eq
  exact ne (congrArg f uw)

variable (l r : ℕ → V) (cut : Fin M → ℕ)
theorem reqC_connected (map : Fin v → V) (hcut : Monotone cut)
    (hf : ∀ t i, fire t i → Forest.Connected l r (cut i) (map (L i)) (map (R i)))
    {i : Fin M} {u w : Fin v} (h : reqC L R fire T i u = reqC L R fire T i w) :
    Forest.Connected l r (cut i) (map u) (map w) := by
  intro f he
  apply reqC_respects L R fire h (f ∘ map)
  intro t _ j hj hit
  exact hf t j hit f (fun k hk => he k (hk.trans_le (hcut hj)))

/-- The signed copy of each fired edge is carried along as well. -/
theorem reqC_paired (map : Fin v → V) (opp : V → V) (inv : Function.Involutive opp)
    (hcut : Monotone cut)
    (hf : ∀ t i, fire t i → Forest.paired l r opp (cut i) (map (L i)) (opp (map (R i))))
    {i : Fin M} {u w : Fin v} (h : reqC L R fire T i u = reqC L R fire T i w) :
    Forest.paired l r opp (cut i) (map u) (opp (map w)) := by
  constructor
  · rw [inv]
    exact reqC_connected L R fire l r cut map hcut
      (fun t j hit => by simpa only [inv (map (R j))] using (hf t j hit).1) h
  · exact reqC_connected L R fire l r cut (opp ∘ map) hcut
      (fun t j hit f he => ((hf t j hit).2 f he).symm) h.symm

end XYSort
end

-- Solutions.SignedLabels
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
theorem selected_card (X : LightTape n d T ℓ) : (selected X).card ≤ selection_size X := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem selected_of_fires (A : Fin M → IndexPair n) (X : LightTape n d T ℓ) (i : Fin M)
    (hf : ∃ t, fires A X t i) :
    (false,(A i).1) ∈ selected X ∧ (true,(A i).2) ∈ selected X := by
  obtain ⟨t,j,hx,hy⟩ := hf
  constructor
  · exact mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩))⟩⟩
  · exact mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hy⟩))⟩⟩

variable (P Q : Fin M → IndexPair n) (a : Input n → ℝ)
theorem value_opp (v : Vertex n) : value a (opp v) = -value a v := by
  rcases v with ⟨b,p⟩
  cases b <;> simp [value,opp]

noncomputable def weight : Coord n M → ℝ := Sum.elim a (gap P Q a)

theorem basis_eval (w : Coord n M → ℝ) (x : Coord n M) : Forest.eval w (basis x) = w x := by
  simp [Forest.eval,basis]

theorem basis_mass (x : Coord n M) : Forest.mass (basis x) = 1 := by
  unfold Forest.mass
  rw [sum_eq_single x]
  · simp [basis]
  · intro i _ h; simp [basis,h]
  · simp

theorem label_eval_P (i : Fin M) :
    Forest.eval (weight P Q a) (label true P i) =
    value a ((encode n).symm (L true Q i)) - value a ((encode n).symm (R true Q i)) := by
  simp [label, Forest.eval_sub, Forest.eval_add, basis_eval, weight, gap, value, L, R]
  ring

theorem label_eval_Q (i : Fin M) :
    Forest.eval (weight P Q a) (label false Q i) =
    value a ((encode n).symm (L false P i)) - value a ((encode n).symm (R false P i)) := by
  simp [label, Forest.eval_add, basis_eval, weight, gap, value, L, R]

theorem label_mass (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :
    Forest.mass (label neg A i) ≤ 3 := by
  have add3 (p q r : Coord n M) :
      Forest.mass (basis p + (basis q + basis r)) ≤ 3 :=
    (Forest.mass_add _ _).trans ((Nat.add_le_add_left (Forest.mass_add _ _) _).trans
      (by simp [basis_mass]))
  cases neg
  · exact add3 _ _ _
  · let u : Coord n M → ℤ :=
      basis (.inl (false,(A i).1)) + basis (.inl (true,(A i).2))
    have hu : Forest.mass (-u) = Forest.mass u := by simp [Forest.mass]
    change Forest.mass (basis (.inr i) - u) ≤ 3
    rw [sub_eq_add_neg]
    apply (Forest.mass_add _ _).trans
    rw [hu,basis_mass]
    exact (Nat.add_le_add_left (Forest.mass_add _ _) _).trans (by simp [basis_mass])

theorem label_input (neg : Bool) (A : Fin M → IndexPair n) (X : LightTape n d T ℓ) (i : Fin M)
    (hf : ∃ t, fires A X t i) (x : Input n) (hx : x ∉ selected X) :
    label neg A i (.inl x) = 0 := by
  obtain ⟨hp,hq⟩ := selected_of_fires A X i hf
  have hp' : x ≠ (false,(A i).1) := fun h => hx (h ▸ hp)
  have hq' : x ≠ (true,(A i).2) := fun h => hx (h ▸ hq)
  cases neg <;> simp [label,basis,hp',hq']

theorem label_gap (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) (h : j ≠ i) :
    label neg A i (.inr j) = 0 := by
  cases neg <;> simp [label,basis,h]

end XYSort.Signed
end

-- Solutions.LightExpressions
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
variable (P Q : Fin M → IndexPair n) (X : LightTape n d T ℓ)
theorem vertex_card (n : ℕ) : Fintype.card (Vertex n) = 4*n :=
  (Fintype.card_congr (encode n)).trans (Fintype.card_fin _)

end XYSort.Signed
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.LightSystems
section
namespace XYSort
open Filter Finset Signed Blocks
theorem digit_params {n : ℕ} (hn : 16 ≤ n) :
    0 < Hpar n ∧ n^5 ≤ (2^digitDepth n)^digitRounds ∧ 2^digitDepth n ≤ 2*(Hpar n)^2 := by
  obtain ⟨hH,hpow,_,_⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have hk : (Hpar n)^2 ≤ 2^digitDepth n := Nat.le_pow_clog (by decide) _
  refine ⟨hH,?_,?_⟩
  · calc
      _ ≤ ((Hpar n)^1000)^5 := Nat.pow_le_pow_left hpow _
      _ = ((Hpar n)^2)^digitRounds := by rw [← pow_mul,← pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hk _
  · have H : 0 < Hpar n := hH
    by_cases h : 1 < (Hpar n)^2
    · have e : 0 < digitDepth n := Nat.clog_pos (by decide) h
      have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      change 2 ^ (digitDepth n).pred < _ at p
      rw [← Nat.succ_pred_eq_of_pos e,pow_succ]
      omega
    · have e : (Hpar n)^2 = 1 := le_antisymm (by omega) (Nat.one_le_pow 2 _ H)
      simp [digitDepth,e]

end XYSort
end

-- Solutions.ModelLists
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ}
/-- The offset works also for an empty list. -/
def offset (A : Fin n → ℤ) : ℤ := ↑(univ.sup fun j => (A j).natAbs)

theorem translated (A : Fin n → ℤ) (j : Fin n) : 0 ≤ A j + offset A := by
  have h := le_sup (f := fun k => (A k).natAbs) (mem_univ j)
  unfold offset
  omega

/-- The paper uses indices starting from one, so the combined perturbation
ranges from 1 through n². -/
def lexCode (p : Cell n) : ℕ := p.1.val * n + p.2.val + 1

theorem lexCode_bound (p : Cell n) : lexCode p ≤ n^2 := by
  have h := Nat.mul_le_mul_right n (show p.1.val+1 ≤ n from p.1.isLt)
  rw [Nat.succ_mul] at h
  rw [pow_two]
  unfold lexCode
  omega

theorem lexCode_lt (p q : Cell n) (h : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) :
    lexCode p < lexCode q := by
  unfold lexCode
  rcases h with ht | ⟨he,ht⟩
  · have hh := Nat.mul_le_mul_right n (show p.1.val + 1 ≤ q.1.val from ht)
    rw [Nat.succ_mul] at hh
    omega
  · rw [he]; omega

def modelA (A : Fin n → ℤ) (j : Fin n) : ℤ :=
  (A j + offset A) * ((n:ℤ)^2+1) + (j.val:ℤ)*n

def modelB (B : Fin n → ℤ) (j : Fin n) : ℤ :=
  (B j + offset B) * ((n:ℤ)^2+1) + j.val + 1

theorem model_val (A B : Fin n → ℤ) (p : Cell n) :
    val (modelA A) (modelB B) p =
      (val A B p + offset A + offset B) * ((n:ℤ)^2+1) + (lexCode p:ℤ) := by
  simp [val,modelA,modelB,lexCode]
  ring

theorem model_nonneg (A B : Fin n → ℤ) (j : Fin n) :
    0 ≤ modelA A j ∧ 0 ≤ modelB B j := by
  have ha := translated A j
  have hb := translated B j
  unfold modelA modelB
  constructor <;> positivity

/-- The new sums have exactly the old lexicographically tie-broken order. -/
theorem model_strict (A B : Fin n → ℤ) (p q : Cell n)
    (h : sumRank A B p < sumRank A B q) :
    val (modelA A) (modelB B) p < val (modelA A) (modelB B) q := by
  rw [model_val,model_val]
  rcases (sumRank_lt_iff A B p q).mp h with h | ⟨he,ht⟩
  · have scaled := mul_le_mul_of_nonneg_right (show val A B p + 1 ≤ val A B q by omega)
      (show (0:ℤ) ≤ (n:ℤ)^2+1 by positivity)
    have cap : (lexCode p:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast lexCode_bound p
    linarith only [scaled,cap,Int.natCast_nonneg (lexCode q)]
  · rw [he]
    exact add_lt_add_right (Int.ofNat_lt.mpr (lexCode_lt p q ht)) _

theorem model_injective (A B : Fin n → ℤ) : Function.Injective (val (modelA A) (modelB B)) := by
  intro p q he
  rcases lt_trichotomy (sumRank A B p) (sumRank A B q) with h|h|h
  · exact ((model_strict A B p q h).ne he).elim
  · exact (mem_allRanks.mp (sumRank_mem A B)).1 h
  · exact ((model_strict A B q p h).ne he.symm).elim

end XYSort.Signed
end

-- Solutions.SharpTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_moment_xySharpTail (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8)) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (3:ℝ)/8 := by
    have he : (8:ℝ)/3 ≤ Real.exp 1 := by
      have h := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)/32 + 1 by norm_num)
        (Real.add_one_le_exp ((1:ℝ)/32)) 32
      rw [← Real.exp_nat_mul, show (↑(32:ℕ) : ℝ) * (1/32) = 1 by norm_num] at h
      exact le_trans (by norm_num) h
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) * (5/8)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8) + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem sharp_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ * (5/8))) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) * (5/8)) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment_xySharpTail (bad i)
      _ = Real.exp (-(∑ i, q i) * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← sum_mul, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem sharp_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => sharp_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end XYSort
end

-- Solutions.Subsample
section
namespace XYSort
open Finset Filter
theorem pattern_decay {n q c m : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n) :
    (((m+1)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) ≤
      1 / (n:ℝ)^10 := by
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hlog := (parameter_bounds hn).2.2.2
  have he : (8:ℝ)*(2*(c:ℝ)+10) ≤ ell n := by exact_mod_cast hl
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (c:ℝ)*(q+1)+10 ≤ q*(2*(c:ℝ)+10) := by nlinarith
  have hprod : ((c:ℝ)*(q+1)+10) * Real.log n ≤ q*(ell n:ℝ)^2 / 8 := by
    calc
      _ ≤ (q*(2*(c:ℝ)+10)) * (ell n:ℝ) := by
        exact mul_le_mul hr hlog (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)*ell n by positivity)]
  calc
    _ ≤ (((n^c)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) := by
      gcongr
    _ = Real.exp (((c:ℝ)*(q+1)) * Real.log n - (q:ℝ)*(ell n:ℝ)^2/8) := by
      rw [← pow_mul, Nat.cast_pow, ← Real.exp_log (pow_pos hp (c*(q+1))),
        Real.log_pow, ← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ Real.exp (-(10 * Real.log n)) := by
      rw [Real.exp_le_exp]
      linarith
    _ = _ := by
      rw [Real.exp_neg, show (10:ℝ) = ↑(10:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hp,
        one_div]

theorem subsample {n q m c H s : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n)
    (hm' : 0 < m) (hH : 0 < H) (hs : q*H*(ell n)^2 ≤ s)
    (F : Finset (Finset (Fin m))) (hF : F.card ≤ (m+1)^(q+1)) :
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ D ∈ F, 2*H*sampleErrors D x ≤ s → H*D.card ≤ m := by
  have : NeZero m := ⟨hm'.ne'⟩
  let G := F.filter fun D => m < H*D.card
  let bad := fun (D : Finset (Fin m)) (_ : Fin s) (j : Fin m) => j ∈ D
  have hp : (0:ℝ) < H := by positivity
  have mp : (0:ℝ) < m := by positivity
  have high : ∀ D ∈ G, (s:ℝ)/H ≤
      ∑ i, ((univ.filter (bad D i)).card : ℝ) / Fintype.card (Fin m) := by
    intro D hD
    have h : (m:ℝ) ≤ H*(D.card:ℝ) := by exact_mod_cast (mem_filter.mp hD).2.le
    have eq (i : Fin s) : univ.filter (bad D i) = D := by ext; simp [bad]
    simp_rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ hp mp]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]
  have prob := sharp_union G bad (s/(2*H)) ((s:ℝ)/H) high
  have expb : ((s/(2*H) : ℕ):ℝ) - (s:ℝ)/H*(5/8) ≤ -((q:ℝ)*(ell n:ℝ)^2/8) := by
    have h1 : ((s/(2*H) : ℕ):ℝ)*(2*H) ≤ (s:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (2*H)
    have h2 : (q:ℝ)*H*(ell n:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast hs
    field_simp
    linarith only [h1,h2]
  have pos : 0 < (Fintype.card (Fin s → Fin m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have gc : G.card ≤ (m+1)^(q+1) := (card_filter_le _ _).trans hF
  have pr := (div_le_iff₀ pos).mpr prob
  refine ⟨_,pr.trans (le_trans ?_ (pattern_decay hn hq hm hl)),?_⟩
  · exact mul_le_mul (Nat.cast_le.mpr gc) (Real.exp_le_exp.mpr expb)
      (Real.exp_pos _).le (by positivity)
  intro x hx D hD low
  by_contra! hn
  exact hx (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hn⟩,mem_filter.mpr ⟨mem_univ x,
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*H)).mpr
      ((Nat.mul_comm _ _).trans_le low)⟩⟩)

end XYSort
end

-- Solutions.SignCount
section
namespace XYSort
open Finset
variable {m q : ℕ}
noncomputable def patterns (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter (fun S => ∃ x, violations A b x = S)

theorem mem_patterns {A : Fin m → Fin q → ℝ} {b : Fin m → ℝ} {S : Finset (Fin m)} :
    S ∈ patterns A b ↔ ∃ x, violations A b x = S := by
  classical
  simp [patterns]

/-- If all violation patterns on S are realized, then the rows in S are independent.
For a putative dependence, choose two assignments that violate exactly its negative
and positive supports respectively. Their difference tests the dependence. -/
theorem shattered_independent (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) (h : (patterns A b).Shatters S) :
    LinearIndepOn ℝ A (↑S : Set (Fin m)) := by
  rw [linearIndepOn_finset_iff]
  intro c hc
  have realize (P : Fin m → Prop) [DecidablePred P] :
      ∃ x : Fin q → ℝ, ∀ i ∈ S, (∑ j, A i j * x j) < b i ↔ P i := by
    obtain ⟨U,hU,he⟩ := h (filter_subset P S)
    obtain ⟨x,rfl⟩ := mem_patterns.mp hU
    refine ⟨x,fun i hi => ?_⟩
    simpa [violations,hi] using (show i ∈ S ∩ violations A b x ↔ i ∈ S.filter P by rw [he])
  obtain ⟨x,hx⟩ := realize (fun i => c i < 0)
  obtain ⟨y,hy⟩ := realize (fun i => 0 < c i)
  let w (i : Fin m) := c i * ((∑ j, A i j * x j) - ∑ j, A i j * y j)
  have hpos (i : Fin m) (hi : i ∈ S) (hne : c i ≠ 0) : 0 < w i := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have ha := (hx i hi).mpr hneg
      have hb := le_of_not_gt (mt (hy i hi).mp (not_lt_of_ge hneg.le))
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (ha.trans_le hb))
    · have ha := (hy i hi).mpr hpos
      have hb := le_of_not_gt (mt (hx i hi).mp (not_lt_of_ge hpos.le))
      exact mul_pos hpos (sub_pos.mpr (ha.trans_le hb))
  have hd (u : Fin q → ℝ) : ∑ i ∈ S, c i * (∑ j, A i j * u j) = 0 := by
    have hj (j : Fin q) : ∑ i ∈ S, c i * A i j = 0 := by
      simpa [Finset.sum_apply,Pi.smul_apply] using congrFun hc j
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hj,zero_mul]
    simp
  have hz : ∑ i ∈ S, w i = 0 := by
    simp only [w, mul_sub, sum_sub_distrib, hd,sub_self]
  intro i hi
  by_contra he
  apply (ne_of_gt (sum_pos' (f := w) (s := S) ?_ ⟨i,hi,hpos i hi he⟩)) hz
  intro j hj
  by_cases h0 : c j = 0
  · simp [w,h0]
  exact (hpos j hj h0).le

private theorem small_sets (m d : ℕ) : ∑ i ∈ Iic d, m.choose i ≤ (m+1)^d := by
  have he : Iic d = range (d+1) := by ext i; simp
  rw [he]
  clear he
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (m+1)^d + m^(d+1) := Nat.add_le_add ih (Nat.choose_le_pow _ _)
      _ ≤ (m+1)^d + (m+1)^d*m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) d)) _
      _ = _ := by ring

theorem sign_count_sharp (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^q := by
  have hv : (patterns A b).vcDim ≤ q := by
    apply Finset.sup_le
    intro S hS
    have hi := shattered_independent A b S (mem_shatterer.mp hS)
    have hc := hi.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hc
  apply (card_le_card_shatterer _).trans
  apply (card_shatterer_le_sum_vcDim (𝒜 := patterns A b)).trans
  rw [Fintype.card_fin]
  exact (small_sets _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hv)

theorem sign_count (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^(q+1) :=
  (sign_count_sharp A b).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _))

end XYSort
end

-- Solutions.Claim41
section
namespace XYSort
open Filter Finset
/-- Claim 4.1. H is the integer parameter rounded up in the paper. A polynomial
bound on the number of rows is uniform; the dimension and H can depend on n. -/
theorem claim41 (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m q H : ℕ, 0 < m → m ≤ n^c → 1 ≤ q → 0 < H →
    ∀ (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ),
    let s := q*H*(ell n)^2
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ z : Fin q → ℝ, 2*H*sampleErrors (violations A b z) x ≤ s →
        H*(violations A b z).card ≤ m := by
  let K := 8*(2*(c+1)+10)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^K)] with n hn hk
  intro m q H hm hp hq hH A b s
  have hle : m+1 ≤ n^(c+1) := by
    rw [pow_succ]; nlinarith
  have hlarge : K ≤ ell n := by
    rw [← Nat.clog_pow 2 K (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  obtain ⟨B,prob,good⟩ := subsample hn hq hle hlarge hm hH le_rfl _ (sign_count A b)
  exact ⟨B,prob,fun x hx z => good x hx _ (mem_patterns.mpr ⟨z,rfl⟩)⟩

end XYSort
end

-- Solutions.BlockSamples
section
namespace XYSort
open Finset Filter
/-- Each block may use a different finite probability space. -/
theorem independent_union {ι : Type} [Fintype ι] (Ω : ι → Type)
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [DecidableEq ι]
    (B : ∀ i, Finset (Ω i)) (ε : ℝ)
    (hp : ∀ i, ((B i).card : ℝ) / Fintype.card (Ω i) ≤ ε) :
    ∃ bad : Finset (∀ i, Ω i),
      (bad.card : ℝ) / Fintype.card (∀ i, Ω i) ≤ Fintype.card ι * ε ∧
      ∀ x ∉ bad, ∀ i, x i ∉ B i := by
  classical
  let T := ∀ i, Ω i
  let A := fun i => univ.filter (fun x : T => x i ∈ B i)
  have bound (i : ι) : ((A i).card : ℝ) ≤ ε * Fintype.card T := by
    let swap : T × Ω i → T × Ω i := fun z => (Function.update z.1 i z.2, z.1 i)
    have inv : ∀ z, swap (swap z) = z := by rintro ⟨x,u⟩; simp [swap]
    let f := fun z : T × Ω i => if z.1 i ∈ B i then (1:ℝ) else 0
    have eq : ∑ z, f z = ∑ z, f (swap z) :=
      sum_bij' (fun z _ => swap z) (fun z _ => swap z)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun z _ => inv z) (fun z _ => inv z) (fun z _ => by rw [inv])
    have lhs : ∑ z, f z = (Fintype.card (Ω i):ℝ) * (A i).card := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp [f,A]
    have rhs : (∑ z, f (swap z)) = (Fintype.card T:ℝ) * (B i).card := by
      rw [Fintype.sum_prod_type]
      simp [f,swap]
    have pos : (0:ℝ) < Fintype.card (Ω i) := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← lhs,eq,rhs]
    apply (mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).mp (hp i)) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  refine ⟨univ.biUnion A,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    apply ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i _ => bound i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  · intro x hx i hi
    exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

/-- Section 5.5, restricted to the blocks with at least one remaining
inequality. The dimensions, sample lengths and solution vectors vary by block. -/
theorem all_block_samples :
    ∀ᶠ n : ℕ in atTop, ∀ k H : ℕ, k ≤ n^2 → 0 < H →
      ∀ (m q : Fin k → ℕ), (∀ i, 0 < m i) → (∑ i, m i) ≤ n^2 →
      (∀ i, 1 ≤ q i) → ∀ (F : ∀ i, Fin (m i) → Fin (q i) → ℝ),
      let s := fun i => blockSampleCount n (q i) H
      let T := ∀ i, Fin (s i) → Fin (m i)
      ∃ bad : Finset T, (bad.card : ℝ) / Fintype.card T ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ z : ∀ i, Fin (q i) → ℝ,
          (∀ i, 2 * H * sampleErrors (violations (F i) 1 (z i)) (x i) ≤ s i) →
          H * (∑ i, (violations (F i) 1 (z i)).card) ≤ ∑ i, m i := by
  filter_upwards [claim41 2,eventually_ge_atTop 2] with n h41 hn
  intro k H hk hH m q hm htotal hq F s T
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0,hm i⟩⟩
  have hle (i : Fin k) : m i ≤ n^2 :=
    (single_le_sum (f := m) (fun j _ => Nat.zero_le _) (mem_univ i)).trans htotal
  choose B hprob correct using fun i => h41 (m i) (q i) H (hm i) (hle i) (hq i) hH (F i) 1
  obtain ⟨bad,hbad,ok⟩ := independent_union (fun i => Fin (s i) → Fin (m i)) B (1/(n:ℝ)^10) (fun i => hprob i)
  refine ⟨bad,hbad.trans ?_,?_⟩
  · rw [Fintype.card_fin]
    have pos : 0 < (n:ℝ) := by positivity
    calc
      _ ≤ (n:ℝ)^2 * (1 / (n:ℝ)^10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = _ := by field_simp
  intro x hx z few
  rw [mul_sum]
  exact sum_le_sum (fun i _ => correct i (x i) (ok x hx i) (z i) (few i))

end XYSort
end

-- Solutions.BlockReduction
section
namespace XYSort
open Finset Filter Signed Blocks
namespace Family
variable {M n : ℕ} (D : Family M)
end Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)}
  {U : Finset (Input n)} {G : Finset (Fin M)} {Φ : Input n → XYSort.Signed.Coord n M → ℤ}
theorem cover_loss (S E L : Finset (Fin M)) (h : S ⊆ (univ \ good) ∪ L ∪ E) :
    S.card ≤ (M - good.card) + L.card + E.card := by
  have h1 := (card_le_card h).trans (card_union_le _ _)
  apply (h1.trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
  simp only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,le_refl]

theorem reduce_plan {q : ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
    (hn : 0 < n) (hl : M - good.card ≤ 2 * groupLoss n (matchingCount n))
    {A : Plan M G} (h : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (size : q + Fintype.card G < n^50)
    (mass : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (causal : ∀ t ∈ good, ∀ i : G, c t i ≠ 0 → i.val ≤ t)
    (lists : ∀ (u : Fin q → ℤ) (d : G → ℤ),
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      ∀ i, 0 < Forest.eval (fun j => (u j:ℝ)) (g i) +
        Forest.eval (fun j => (d j:ℝ)) (c i) → sumRank A B (Q i) < sumRank A B (P i)) :
    ∃ D : Family M, D.OfPlan A n (Hpar n) digitRounds good c ∧
      D.Reduces P Q := by
  let S := A.kept n (Hpar n) good
  obtain ⟨l,hl',⟨R⟩⟩ := row_partition S (A.block (Hpar n))
  let D : Family M := ⟨l,R.m,fun i => (A.cols (Hpar n) digitRounds (R.id i)).card,
    R.row,fun i j => A.matrix (Hpar n) digitRounds (R.id i) c (R.row i j)⟩
  have hM : S.card ≤ M := by simpa using card_le_univ S
  have hg : good.card ≤ M := by simpa using card_le_univ good
  have mem (i j) := mem_sdiff.mp (R.mem i j)
  refine ⟨D,⟨l,R,rfl⟩,hl'.trans hM,R.size.le.trans hM,R.pos,?_,?_,?_⟩
  · intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    exact h.cols_pos (mem i j).1 (mem i j).2 (R.label i j)
  · intro i
    obtain ⟨x,hx⟩ := h.unit_margin (R.id i)
    exact ⟨x,fun j => hx _ (mem i j).1 (mem i j).2 (R.label i j)⟩
  · intro x
    obtain ⟨u,d,lift⟩ := h.restore_matrix hn size mass causal R x
    obtain ⟨X,Y,nonneg,inj,model⟩ := lists u d
    have ok : ∀ i j, j ∉ D.errors x i → sumRank X Y (Q (R.row i j)) <
        sumRank X Y (P (R.row i j)) := by
      intro i j hj
      apply model
      apply lift i j
      exact le_of_not_gt (fun lt => hj (mem_filter.mpr ⟨mem_univ j,lt⟩))
    refine ⟨X,Y,nonneg,inj,ok,?_⟩
    let wrong := fun t => ¬ sumRank X Y (Q t) < sumRank X Y (P t)
    have cover : univ.filter wrong ⊆ (univ \ good) ∪ A.lost n (Hpar n) good ∪ S.filter wrong := by
      intro t ht
      by_cases f : t ∈ good
      · by_cases cut : t ∈ A.lost n (Hpar n) good
        · exact mem_union_left _ (mem_union_right _ cut)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,cut⟩,(mem_filter.mp ht).2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,f⟩))
    apply (cover_loss _ _ _ cover).trans
    refine Nat.add_le_add (Nat.add_le_add hl
      (h.loss.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hg)))) ?_
    rw [R.count wrong]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro j hj
    by_contra e
    exact (mem_filter.mp hj).2 (ok i j e)

end XYSort
end

-- Solutions.Rounding
section
namespace XYSort
theorem rounding {m q : ℕ} (F : Fin m → Fin q → ℝ) (z : Fin q → ℝ)
    (u : Fin q → ℤ) (R : ℝ) (hR : 2 ≤ R) (hq : (q : ℝ) ≤ R)
    (hF : ∀ i j, |F i j| ≤ R) (hu : ∀ j, |(u j : ℝ) - R^10 * z j| ≤ 1)
    (i : Fin m) (hi : 1 / (2*R^6) ≤ ∑ j, F i j * z j) :
    1 ≤ ∑ j, F i j * (u j : ℝ) := by
  have hpos : 0 < R := by linarith
  have hh : 4 ≤ R^2 := by nlinarith
  have he (j : Fin q) : R^10 * (F i j * z j) - F i j * (u j : ℝ) ≤ R := by
    have hn := (abs_le.mp (show |F i j * ((u j : ℝ) - R^10 * z j)| ≤ R from by
      rw [abs_mul]
      exact (mul_le_mul (hF i j) (hu j) (abs_nonneg _) hpos.le).trans (by simp))).1
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hl : R^4 / 2 ≤ R^10 * ∑ j, F i j * z j := by
    calc
      _ = R^10 * (1 / (2*R^6)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hqr := mul_le_mul_of_nonneg_right hq hpos.le
  nlinarith [sq_nonneg (R^2 - 2)]

end XYSort
end

-- Solutions.CrossBatches
section
namespace XYSort.Cross
open Finset
variable {M n q r : ℕ}
/-- For each tagged cross pair that occurs at least r times, take its first
r occurrences. Process batches in order of the first time their respective
thresholds are met, allowing several pairs to reach r on the same row. -/
theorem batches (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (r : ℕ) [NeZero r] : ∃ K, Nonempty (Batches tag P Q r K) := by
  let D := Bool × Bool × Fin q × Fin n × Fin n
  let hits := fun (d : D) (t : Fin M) => univ.filter fun j =>
    j ≤ t ∧ tag j = d.2.2.1 ∧ pairCoord d.1 (P j) = d.2.2.2.1 ∧
      pairCoord d.2.1 (Q j) = d.2.2.2.2
  let ready := fun d => univ.filter fun t => r ≤ (hits d t).card
  let active := univ.filter fun d => (ready d).Nonempty
  let first := fun d : active => (ready d.val).min' (mem_filter.mp d.property).2
  let e := (Fintype.equivFin active).symm
  let idx := (Tuple.sort (first ∘ e)).trans e
  let endTime := fun k => first (idx k)
  have hm : Monotone endTime := Tuple.monotone_sort (first ∘ e)
  let S := fun k => hits (idx k).val (endTime k)
  have hsize (k) : r ≤ (S k).card :=
    (mem_filter.mp ((ready (idx k).val).min'_mem (mem_filter.mp (idx k).property).2)).2
  let occ := fun k => (S k).orderEmbOfFin rfl ∘ Fin.castLE (hsize k)
  have prop (k i) : occ k i ≤ endTime k ∧ tag (occ k i) = (idx k).val.2.2.1 ∧
      pairCoord (idx k).val.1 (P (occ k i)) = (idx k).val.2.2.2.1 ∧
      pairCoord (idx k).val.2.1 (Q (occ k i)) = (idx k).val.2.2.2.2 :=
    (mem_filter.mp ((S k).orderEmbOfFin_mem rfl (Fin.castLE (hsize k) i))).2
  refine ⟨_,⟨⟨fun k => (idx k).val.1,fun k => (idx k).val.2.1,occ,?_,endTime,hm,
    fun k i => (prop k i).1,?_,?_,?_,?_⟩⟩⟩
  · exact fun k => ((S k).orderEmbOfFin rfl).injective.comp (Fin.castLE_injective (hsize k))
  · exact fun k i => (prop k i).2.1.trans (prop k 0).2.1.symm
  · exact fun k i => (prop k i).2.2.1.trans (prop k 0).2.2.1.symm
  · exact fun k i => (prop k i).2.2.2.trans (prop k 0).2.2.2.symm
  · intro t ht
    obtain ⟨b,hb⟩ := not_forall.mp ht
    obtain ⟨c,hc⟩ := not_forall.mp hb
    let d : D := (b,c,tag t,pairCoord b (P t),pairCoord c (Q t))
    have hready : t ∈ ready d := mem_filter.mpr ⟨mem_univ _,Nat.le_of_not_gt hc⟩
    have ha : d ∈ active := mem_filter.mpr ⟨mem_univ _,t,hready⟩
    obtain ⟨k,hk⟩ := idx.surjective ⟨d,ha⟩
    refine ⟨k,?_,?_,?_,?_⟩
    · unfold endTime
      rw [hk]
      exact (ready d).min'_le t hready
    · exact (show (idx k).val.2.2.1 = tag t by rw [hk]).symm.trans (prop k 0).2.1.symm
    · refine Eq.trans ?_ (prop k 0).2.2.1.symm
      rw [hk]
    · refine Eq.trans ?_ (prop k 0).2.2.2.symm
      rw [hk]

end XYSort.Cross
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

/-- Integer evaluation of each expression on the two sets of retained coordinates. -/
noncomputable def raw (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (p : Input n) : ℤ :=
  (∑ j, Φ p (.inl (coordOf U j)) * u j) + ∑ j : G, Φ p (.inr j.val) * d j

theorem raw_difference (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (i : Fin M) :
    let x := fun j => raw Φ U G u d (false,j)
    let y := fun j => raw Φ U G u d (true,j)
    Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
      Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) =
      (val x y (P i) : ℝ) - (val x y (Q i) : ℝ) := by
  simp only [Forest.eval,compactInputs,compactGaps,row,Pi.add_apply,Pi.sub_apply,
    val,raw,Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_mul,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  ring

theorem model_lists (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ) :
    ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      ∀ i, 0 < Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
        Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) →
        sumRank A B (Q i) < sumRank A B (P i) := by
  let x := fun j => raw Φ U G u d (false,j)
  let y := fun j => raw Φ U G u d (true,j)
  refine ⟨modelA x,modelB y,model_nonneg x y,model_injective x y,?_⟩
  intro i hi
  rw [raw_difference,sub_pos] at hi
  apply (sumRank_lt_iff _ _ _ _).mpr
  left
  apply model_strict
  apply (sumRank_lt_iff _ _ _ _).mpr
  exact .inl (Int.cast_lt.mp hi)

end XYSort.Cross
end

-- Solutions.MixedLight
section
namespace XYSort.Cross
open Finset Filter Signed
variable {n M m q : ℕ}
/-- Request connectivity computed on the subsequence transfers to the original
timeline. Monotonicity guarantees that every earlier request is already
connected by the cutoff of the current comparison. -/
theorem paired_subsequence (P Q : Fin M → IndexPair n) (X : RoundTape n)
    (e : Fin m → Fin M) (mono : Monotone e)
    (l r : ℕ → Vertex n) (h : ∀ j, Requested P Q X l r (e j))
    (i : Fin m) (hi : i ∉ lightExceptions (P ∘ e) (Q ∘ e) X) :
    LightPaired P Q l r (e i) := by
  simp only [lightExceptions,mem_union,unjoined,mem_filter,mem_univ,true_and,
    not_or,ne_eq,not_not] at hi
  let cut := fun j => 4*(e j).val+4
  have sm : Monotone cut := fun _ _ hle =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (mono hle)) 4
  have neg := reqC_paired (L true (Q ∘ e)) (R true (Q ∘ e)) (fires (P ∘ e) X)
    l r cut (encode n).symm opp opp_inv sm
  have pos := reqC_paired (L false (P ∘ e)) (R false (P ∘ e)) (fires (Q ∘ e) X)
    l r cut (encode n).symm opp opp_inv sm
  simp only [L,R,Equiv.symm_apply_apply,opp,Bool.not_true,Bool.not_false,
    Function.comp_apply] at neg pos
  constructor
  · simpa [cut,L,R,opp] using pos (fun t j fire => (h j).2 ⟨t,fire⟩) hi.2
  · simpa [cut,L,R,opp] using neg (fun t j fire => (h j).1 ⟨t,fire⟩) hi.1

/-- Claim 4.2 on a mixed sequence. The exceptional rows are fixed before
the ambient forest is chosen, so the other edges may depend on the tape. -/
theorem mixed_light :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
    ∀ (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, selection_size X < volumeLimit n ∧
        ∃ E : Finset (Fin M), E.card ≤ 2 * groupLoss n q ∧
          ∀ l r : ℕ → Vertex n,
          (∀ i, LightAt tag P Q (lightR n) i → Requested P Q X l r i) →
          ∀ i ∉ E, LightAt tag P Q (lightR n) i → LightPaired P Q l r i := by
  classical
  filter_upwards [claim42] with n h42
  intro M q hq tag P Q hp hq'
  let S := univ.filter (LightAt tag P Q (lightR n))
  let e := S.orderEmbOfFin rfl
  have light (i : Fin S.card) : LightAt tag P Q (lightR n) (e i) :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have hl := light_subsequence tag P Q e e.monotone e.injective light
  obtain ⟨B,prob,ok⟩ := h42 S.card q hq (tag ∘ e) (P ∘ e) (Q ∘ e) hl
    (fun _ _ h1 h2 => e.injective (hp _ _ h1 h2))
    (fun _ _ h1 h2 => e.injective (hq' _ _ h1 h2))
  refine ⟨B,prob,?_⟩
  intro X hx
  obtain ⟨size,loss⟩ := ok X hx
  refine ⟨size,(lightExceptions (P ∘ e) (Q ∘ e) X).image e,card_image_le.trans loss,?_⟩
  intro l r req i hi hl'
  have hmem : i ∈ Set.range e := by
    unfold e
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,hl'⟩
  obtain ⟨j,rfl⟩ := hmem
  exact paired_subsequence P Q X e e.monotone l r (fun k => req _ (light k)) j
    (fun hj => hi (mem_image_of_mem e hj))

end XYSort.Cross
end

-- Solutions.MixedRow
section
namespace XYSort.Cross
open Finset Signed
variable {n M K q : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin q} {D : HeavyData n M K} {X : RoundTape n}
  {l r : ℕ → Vertex n} {lab : ℕ → MixedCoord n M K → ℤ}
theorem pair_format (S : Forest.State (Vertex n) (MixedCoord n M K))
    (t : Fin M) (both : LightPaired P Q l r t ∨ HeavyPaired P Q D l r t) :
    let φ := Forest.phi S opp
    ∃ x y u v : Vertex n,
      Forest.paired l r opp (4*t.val+4) x y ∧ Forest.paired l r opp (4*t.val+4) u v ∧
      row P Q (formula S) t = φ x + φ y + (φ u + φ v) ∧
      ∀ a, value a x + value a y + (value a u + value a v) = gap P Q a t := by
  intro φ
  rcases both with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · refine ⟨_,_,_,_,hl,hr,?_,?_⟩
    · funext i
      simp [row,formula,φ,Forest.phi,opp]
      ring
    · intro a
      simp [value,gap]
      ring
  · refine ⟨_,_,_,_,hl,hr,?_,?_⟩
    · funext i
      cases D.b t <;> cases D.c t <;>
        simp [row,formula,φ,Forest.phi,opp,term,pairCoord] <;> ring
    · intro a
      cases D.b t <;> cases D.c t <;>
        simp [value,gap,term,pairCoord] <;> ring

theorem ScheduleOK.row_spec (s : ScheduleOK tag P Q D X l r lab)
    (hn : 16 ≤ n) (t : Fin M) (both : LightPaired P Q l r t ∨ HeavyPaired P Q D l r t) :
    let C := row P Q (formula (Forest.scan l r lab (4*M))) t
    Forest.mass C ≤ n^4 ∧ (∀ j, t < j → C (.inr j) = 0) ∧
      ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) C = 2 * gap P Q a t := by
  intro C
  obtain ⟨x,y,u,v,hl,hr,eq,val⟩ := pair_format (Forest.scan l r lab (4*M)) t both
  have cut : 4*t.val+4 ≤ 4*M := by omega
  have exactrow (a) := Forest.good_comparison l r lab opp cut hl hr (mixedWeight P Q a (D.w a))
    (value a) (value_opp a) (fun j hj _ => (s.2.2 j hj).2.2.2.2 a)
  unfold C
  rw [eq]
  refine ⟨?_,?_,fun a => (exactrow a).2.trans (congrArg (2*·) (val a))⟩
  · have h := Forest.good_mass (B := 2+8*n) l r lab opp cut
      (fun j hj => (s.2.2 j ((Forest.mem_kept _ _ _).mp hj).1).1) hl hr
    rw [vertex_card] at h
    apply h.trans
    have low := Nat.pow_le_pow_left hn 2
    calc
      _ ≤ 160*n^2 := by nlinarith
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · intro j hj
    apply (exactrow 0).1
    intro k hk _
    exact (s.2.2 k (by omega)).2.2.1 j (by omega)

theorem ScheduleOK.support (s : ScheduleOK tag P Q D X l r lab)
    (hd : HeavyOK tag P Q (lightR n) D) :
    let Φ := formula (Forest.scan l r lab (4*M))
    ∃ G : Finset (Fin M), G.card ≤ 12*n ∧
      (∀ x u, u ∉ sources D X → Φ x (.inl u) = 0) ∧ (∀ x j, j ∉ G → Φ x (.inr j) = 0) := by
  classical
  intro Φ
  have few (k : ℕ) : ∃ S : Finset (Fin M), S.card ≤ 2 ∧
      (k < 4*M → ∀ j, j ∉ D.G → j ∉ S → lab k (.inr j) = 0) := by
    by_cases h : k < 4*M
    · obtain ⟨S,hs,hz⟩ := (s.2.2 k h).2.2.2.1
      exact ⟨S,hs,fun _ => hz⟩
    · exact ⟨∅,by simp,fun hk => (h hk).elim⟩
  choose used hsize hsupport using few
  let R := Forest.kept l r lab (4*M)
  have cap := Forest.support_count l r lab used (4*M) 2 (fun k _ => hsize k)
  rw [vertex_card] at cap
  refine ⟨D.G ∪ R.biUnion used,?_,?_,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add hd.gaps cap).trans (by omega))
  · intro x u hu
    have hz := Forest.untouched l r lab (.inl u) (4*M)
      (fun k hk _ => (s.2.2 k hk).2.1 u hu)
    simp [Φ,formula,Forest.phi,hz]
  · intro x j hj
    have hz : ∀ k < 4*M, Forest.taken l r lab k → lab k (.inr j) = 0 := by
      intro k hk took
      exact hsupport k hk j (fun e => hj (mem_union_left _ e)) (fun e =>
        hj (mem_union_right _ (mem_biUnion.mpr ⟨k,(Forest.mem_kept _ _ _).mpr ⟨hk,took⟩,e⟩)))
    have zero := Forest.untouched l r lab (.inr j) (4*M) hz
    simp [Φ,formula,Forest.phi,zero]

end XYSort.Cross
end

-- Solutions.ForestHeight
section
namespace XYSort.Forest
variable {V I : Type} [DecidableEq V] (l r : ℕ → V) (e : ℕ → I → ℤ)
/-- The representative of each component has zero potential. -/
theorem scan_root (t : ℕ) (x : V) :
    let S := scan l r e t
    S.name (S.name x) = S.name x ∧ S.pot (S.name x) = 0 := by
  induction t generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    dsimp only [scan] at ih ⊢
    by_cases h : (scan l r e t).name (l t) = (scan l r e t).name (r t)
    · simpa only [join,if_pos h] using ih x
    by_cases hx : (scan l r e t).name x = (scan l r e t).name (l t)
    · simp [join,h,hx,(ih (r t)).1,(ih (r t)).2,Ne.symm h]
      rfl
    · simp [join,h,hx,(ih x).1,(ih x).2]
      rfl

variable [Fintype I] [Fintype V]
theorem pot_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B) (x : V) :
    mass ((scan l r e t).pot x) ≤ Fintype.card V * B := by
  obtain ⟨he,hz⟩ := scan_root l r e t x
  have h := diff_mass l r e hc ((connected_iff l r e t).mpr he.symm)
  rwa [hz,sub_zero] at h

theorem phi_mass {t B : ℕ} (opp : V → V) (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (x : V) : mass (phi (scan l r e t) opp x) ≤ 2 * Fintype.card V * B := by
  unfold phi
  rw [sub_eq_add_neg,Nat.mul_assoc,two_mul]
  apply (mass_add _ _).trans
  apply Nat.add_le_add (pot_mass l r e hc x)
  simpa [mass] using pot_mass l r e hc (opp x)

end XYSort.Forest
namespace XYSort.Cross
open Signed
variable {n M K q : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin q} {D : HeavyData n M K} {X : RoundTape n}
  {l r : ℕ → Vertex n} {lab : ℕ → MixedCoord n M K → ℤ}
theorem ScheduleOK.formula_mass (s : ScheduleOK tag P Q D X l r lab)
    (hn : 16 ≤ n) (i : Input n) :
    Forest.mass (formula (Forest.scan l r lab (4*M)) i) ≤ n^4 := by
  have h := Forest.phi_mass (t := 4*M) (B := 2+8*n) l r lab opp
    (fun j hj => (s.2.2 j ((Forest.mem_kept _ _ _).mp hj).1).1) (false,i)
  rw [vertex_card] at h
  apply h.trans
  have low := Nat.pow_le_pow_left hn 2
  calc
    _ ≤ 80*n^2 := by nlinarith
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end XYSort.Cross
end

-- Solutions.MixedSchedule
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {n M K q : ℕ} {I : Type}
section Schedule
variable (hn : 0 < n) (p : Fin M → Bool → Proposal n I)
theorem step_edge (t : Fin M) (b : Bool) :
    let k := 4*t.val + (if b then 2 else 0)
    left hn p k = (p t b).u ∧ right hn p k = opp (p t b).v ∧
    left hn p (k+1) = (p t b).v ∧ right hn p (k+1) = opp (p t b).u := by
  intro k
  have h₀ : step hn p k = p t b := by
    have h : k/4 = t.val := by unfold k; split <;> omega
    have m : decide (2 ≤ k%4) = b := by cases b <;> simp [k]
    simp [step,h,m,t.isLt]
  have h₁ : step hn p (k+1) = p t b := by
    have h : (k+1)/4 = t.val := by unfold k; split <;> omega
    have m : decide (2 ≤ (k+1)%4) = b := by cases b <;> simp [k]; omega
    simp [step,h,m,t.isLt]
  have h : k%2 = 0 := by unfold k; split <;> omega
  simp [left,right,h₀,h₁,h,show (k+1)%2 ≠ 0 by omega]

private theorem step_paired (t : Fin M) (b : Bool) :
    Forest.paired (left hn p) (right hn p) opp (4*t.val+4) (p t b).u (p t b).v := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := step_edge hn p t b
  constructor
  · intro f hf
    rw [← h₀,← h₁]
    exact hf _ (by split <;> omega)
  · intro f hf
    rw [← h₂,← h₃]
    exact hf _ (by split <;> omega)

private theorem step_eval [Fintype I] (w : I → ℝ) (a : Input n → ℝ)
    (he : ∀ i b, Forest.eval w (p i b).z = value a (p i b).u + value a (p i b).v) (k : ℕ) :
    Forest.eval w (step hn p k).z = value a (left hn p k) - value a (right hn p k) := by
  have h : Forest.eval w (step hn p k).z =
      value a (step hn p k).u + value a (step hn p k).v := by
    unfold step
    split
    · exact he _ _
    · simp [loop,Forest.eval,value_opp]
  rw [h]
  unfold left right
  dsimp only
  split <;> rw [value_opp] <;> ring

end Schedule
variable {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n} {D : HeavyData n M K}
def Valid (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (X : RoundTape n)
    (i : Fin M) (s : Proposal n (MixedCoord n M K)) : Prop :=
  Forest.mass s.z ≤ 2+8*n ∧
  (∀ x, x ∉ sources D X → s.z (.inl x) = 0) ∧
  (∀ j, i < j → s.z (.inr j) = 0) ∧
  (∃ S : Finset (Fin M), S.card ≤ 2 ∧ ∀ j, j ∉ D.G → j ∉ S → s.z (.inr j) = 0) ∧
  ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) s.z = value a s.u + value a s.v

private theorem loop_valid (P Q : Fin M → IndexPair n) (D : HeavyData n M K)
    (X : RoundTape n) (i : Fin M) (u : Vertex n) : Valid P Q D X i (loop u) := by
  refine ⟨by simp [loop,Forest.mass], fun _ _ => rfl, fun _ _ => rfl,
    ⟨∅, by simp, fun _ _ _ => rfl⟩,?_⟩
  intro a
  simp [loop,Forest.eval,value_opp]

private theorem embed_mass (z : XYSort.Signed.Coord n M → ℤ) :
    Forest.mass (embedLabel (K := K) z) = Forest.mass z := by
  simp [Forest.mass,Fintype.sum_sum_type,embedLabel]

private theorem embed_eval (a : Input n → ℝ) (w : Fin K → ℝ) (z : XYSort.Signed.Coord n M → ℤ) :
    Forest.eval (mixedWeight P Q a w) (embedLabel z) = Forest.eval (weight P Q a) z := by
  simp [Forest.eval,Fintype.sum_sum_type,embedLabel,mixedWeight,weight]

private theorem request_valid (hn : 0 < n) (neg : Bool) (A B : Fin M → IndexPair n)
    (X : RoundTape n) (i : Fin M)
    (h : ∀ a, Forest.eval (weight P Q a) (label neg A i) =
      value a (neg,false,(B i).1) + value a (neg,true,(B i).2)) :
    Valid P Q D X i (request neg A B X i) := by
  unfold request
  split
  next fire =>
    refine ⟨?_,?_,?_,⟨{i}, by simp, ?_⟩,?_⟩
    · exact (embed_mass _).le.trans ((label_mass neg A i).trans (by omega))
    · rintro (x|x) hx
      · apply label_input neg A X i fire x
        exact fun hx' => hx (mem_union_left _ (mem_image_of_mem _ hx'))
      · rfl
    · exact fun j hj => label_gap neg A i j hj.ne'
    · exact fun j _ hj => label_gap neg A i j (by simpa using hj)
    · intro a
      exact (embed_eval a (D.w a) _).trans (h a)
  next => exact loop_valid _ _ _ _ _ _

private theorem complementary (a : Input n → ℝ) (i : Fin M) (b c : Bool) :
    gap P Q a i - (value a (term false b (P i)) + value a (term true c (Q i))) =
      value a (term false (!b) (P i)) + value a (term true (!c) (Q i)) := by
  cases b <;> cases c <;> simp [gap,value,term,pairCoord] <;> ring

private theorem heavy_valid (h : HeavyOK tag P Q (lightR n) D) (X : RoundTape n)
    (i : Fin M) (hi : ¬ LightAt tag P Q (lightR n) i) (b : Bool) :
    Valid P Q D X i (heavy P Q D i b) := by
  obtain ⟨hm,hu,hf,hg,⟨j,hj⟩,he⟩ := h.valid i hi
  have hs : ∀ x, x ∉ sources D X → D.e i (.inl x) = 0 := by
    rintro (x|x) hx
    · exact hu x
    · exact hf x fun h => hx (mem_union_right _ (mem_image_of_mem _ h))
  cases b
  · exact ⟨by simpa [heavy] using hm.trans (show 1+8*n ≤ 2+8*n by omega), hs, hg,
      ⟨{j},by simp,fun k hk hkj => hj k hk (by simpa using hkj)⟩,he⟩
  · simp only [heavy,if_true,Valid]
    refine ⟨?_,?_,?_,⟨{i,j},?_,?_⟩,?_⟩
    · rw [sub_eq_add_neg]
      apply (Forest.mass_add _ _).trans
      rw [embed_mass,basis_mass,show Forest.mass (-D.e i) = Forest.mass (D.e i) by simp [Forest.mass]]
      omega
    · rintro (x|x) hx <;> rw [Pi.sub_apply,hs _ hx] <;> simp [embedLabel,basis]
    · intro k hk
      simp [hg k hk,embedLabel,basis,hk.ne']
    · exact (card_insert_le _ _).trans (by simp)
    · intro k hk hkj
      simp only [mem_insert,mem_singleton,not_or] at hkj
      simp [hj k hk hkj.2,embedLabel,basis,hkj.1]
    · intro a
      rw [Forest.eval_sub,embed_eval,basis_eval,he]
      exact complementary a i _ _

private theorem proposals_valid (hn : 0 < n) (h : HeavyOK tag P Q (lightR n) D)
    (X : RoundTape n) (i : Fin M) (b : Bool) :
    Valid P Q D X i (proposals tag P Q D X i b) := by
  unfold proposals
  split
  · split
    · apply request_valid hn
      intro a
      simpa [L,R,value] using label_eval_Q P Q a i
    · apply request_valid hn
      intro a
      simpa [L,R,value,sub_eq_add_neg] using label_eval_P P Q a i
  next hi => exact heavy_valid h X i hi b

theorem exact_schedule (hn : 0 < n) (h : HeavyOK tag P Q (lightR n) D) (X : RoundTape n) :
    let p := proposals tag P Q D X
    ScheduleOK tag P Q D X (left hn p) (right hn p) (fun k => (step hn p k).z) := by
  intro p
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · intro hf
      have eq : p i false = (⟨(true,false,(Q i).1),(true,true,(Q i).2),
          embedLabel (label true P i)⟩ : Proposal n (MixedCoord n M K)) := by
        simp [p,proposals,hi,request,hf]
      have hp := step_paired hn p i false
      rwa [eq] at hp
    · intro hf
      have eq : p i true = (⟨(false,false,(P i).1),(false,true,(P i).2),
          embedLabel (label false Q i)⟩ : Proposal n (MixedCoord n M K)) := by
        simp [p,proposals,hi,request,hf]
      have hp := step_paired hn p i true
      rwa [eq] at hp
  · intro i hi
    have he (b : Bool) : p i b = heavy P Q D i b := by simp [p,proposals,hi]
    have h₀ := step_paired hn p i false
    have h₁ := step_paired hn p i true
    rw [he] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · intro k hk
    have lt : k / 4 < M := by omega
    have v : Valid P Q D X ⟨k/4,lt⟩ (step hn p k) := by
      rw [step,dif_pos lt]
      exact proposals_valid hn h X _ _
    exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,fun a =>
      step_eval hn p _ a (fun i b => (proposals_valid hn h X i b).2.2.2.2 a) k⟩

/-- A single four-step schedule for all comparisons. All choices are
independent of the input values. Each label uses at most two gaps beyond
the auxiliary forest, and no gap later than its comparison time. -/
theorem mixed_schedule (hn : 0 < n) (h : HeavyOK tag P Q (lightR n) D) (X : RoundTape n) :
    ∃ (l r : ℕ → Vertex n) (lab : ℕ → MixedCoord n M K → ℤ),
      ScheduleOK tag P Q D X l r lab := by
  let p := proposals tag P Q D X
  exact ⟨left hn p, right hn p, fun k => (step hn p k).z,exact_schedule hn h X⟩

end XYSort.Cross
end

-- Solutions.Auxiliary
section
namespace XYSort.Auxiliary
open Finset
variable {V I : Type} {r T : ℕ}
variable (E : ℕ → Fin r → V × V)
theorem extends_old (t : ℕ) : relation E t ≤ relation E (t+1) := by
  intro x y h
  rw [relation]
  exact Relation.EqvGen.rel x y (.inl h)

theorem joins_new (t : ℕ) (fresh : FreshBatch (relation E t) (E t)) (i : Fin r) :
    (relation E (t+1)).r (E t i).1 (E t i).2 := by
  rw [relation]
  exact Relation.EqvGen.rel _ _ (.inr ⟨fresh,i,rfl⟩)

theorem count [Fintype V] [DecidableEq V]
    (deg : ∀ t < T, ∀ v, (univ.filter (fun i => (E t i).1 = v)).card +
      (univ.filter (fun i => (E t i).2 = v)).card ≤ 2) :
    freshCount (relation E) E T * r ≤ 2 * Fintype.card V * Nat.log 2 (Fintype.card V) :=
  repeated_bound _ _ (fun t _ => extends_old E t) (fun t _ => joins_new E t) deg

variable [NeZero r]
private theorem edge_at {t : ℕ} (fresh : FreshBatch (relation E t) (E t))
    (i : Fin r) : edge E (i.val+r*t) = E t i := by
  have hd : (i.val+r*t) / r = t := by
    rw [Nat.add_mul_div_left _ _ (NeZero.pos r), Nat.div_eq_of_lt i.isLt, zero_add]
  have hi : index r (i.val+r*t) = i := Fin.ext (by simp [index, Nat.mod_eq_of_lt i.isLt])
  simp [edge,hd,hi,fresh]

theorem recorded (t : ℕ) (x y : V) (conn : (relation E t).r x y) :
    Forest.Connected (lhs E) (rhs E) (r*t) x y := by
  intro f H
  induction t generalizing x y with
  | zero =>
    rw [relation] at conn
    exact congrArg f conn
  | succ t ih =>
    have prev : ∀ k < r*t, f (lhs E k) = f (rhs E k) := by
      intro k hk
      apply H
      rw [Nat.mul_succ]
      omega
    rw [relation] at conn
    induction conn with
    | rel a b h =>
      rcases h with h | ⟨fresh,i,eq⟩
      · exact ih a b h prev
      · have hi := H (i.val+r*t) (by rw [Nat.mul_succ]; omega)
        simpa [lhs,rhs,edge_at E fresh i,eq] using hi
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g

variable [DecidableEq V]
variable (gap : ℕ → Fin r → I → ℤ) (var : ℕ → I → ℤ)
private theorem usesFresh (k : ℕ)
    (hk : Forest.taken (lhs E) (rhs E) (label gap var) k) :
    FreshBatch (relation E (k/r)) (E (k/r)) := by
  by_contra h
  apply hk
  simp [lhs,rhs,edge,h]

omit [DecidableEq V] [NeZero r] in
theorem first_spec {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    (relation E t).r (E t (first E h)).1 (E t (first E h)).2 :=
  (mem_linked E _ _).mp ((linked E t).min'_mem _)

theorem expression_support (t : ℕ) (j : I)
    (hgap : ∀ u ≤ t, ∀ i, gap u i j = 0)
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → var u j = 0) :
    expression E gap var t j = 0 := by
  unfold expression
  split
  next h => exact hvar t le_rfl h
  next h =>
    have empty := Forest.untouched (lhs E) (rhs E) (label gap var) j (r*t)
    have zero (k : ℕ) (hk : k < r*t) (taken : Forest.taken (lhs E) (rhs E) (label gap var) k) :
        label gap var k j = 0 := by
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      simp [label,hgap _ hu.le,hvar _ hu.le (usesFresh E gap var _ taken)]
    simp [empty zero, hgap t le_rfl]

variable [Fintype I]
/-- For every occurrence the shared cross sum plus the complementary
difference equals its gap. This suffices for correctness even if many
candidate edges in an inserted batch are ignored by the forest scan. -/
theorem expression_value (t : ℕ) (w : I → ℝ) (a : V → ℝ) (cross : ℕ → ℝ)
    (hgap : ∀ u ≤ t, ∀ i, Forest.eval w (gap u i) =
      cross u + (a (E u i).1 - a (E u i).2))
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → Forest.eval w (var u) = cross u) :
    Forest.eval w (expression E gap var t) = cross t := by
  unfold expression
  split
  next h => exact hvar t le_rfl h
  next h =>
    have labels (k : ℕ) (hk : k < r*t) (take : Forest.taken (lhs E) (rhs E) (label gap var) k) :
        Forest.eval w (label gap var k) = a (lhs E k) - a (rhs E k) := by
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      have hf := usesFresh E gap var k take
      rw [label, Forest.eval_sub, hgap _ hu.le, hvar _ hu.le hf]
      simp [lhs,rhs,edge,hf]
    let i := first E h
    have conn := recorded E t (E t i).1 (E t i).2 (first_spec E h)
    have path := Forest.exact_diff (lhs E) (rhs E) (label gap var) w a (r*t) labels
      ((Forest.connected_iff _ _ _ _).mp conn)
    dsimp only
    rw [Forest.eval_sub, hgap t le_rfl, path]
    ring

private theorem mass_sub (p q : I → ℤ) :
    Forest.mass (p - q) ≤ Forest.mass p + Forest.mass q := by
  rw [sub_eq_add_neg]
  have h := Forest.mass_add p (-q)
  simpa [Forest.mass] using h

/-- Each primary edge uses just one auxiliary path. If each new variable and
source gap has unit mass, that path contributes at most twice the number of
vertices to the total absolute coefficient bound. -/
theorem expression_mass [Fintype V] (t : ℕ)
    (hgap : ∀ u ≤ t, ∀ i, Forest.mass (gap u i) ≤ 1)
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → Forest.mass (var u) ≤ 1) :
    Forest.mass (expression E gap var t) ≤ 1 + Fintype.card V * 2 := by
  unfold expression
  split
  next h => exact (hvar _ le_rfl h).trans (Nat.le_add_right _ _)
  next h =>
    have labels (k : ℕ) (hk : k ∈ Forest.kept (lhs E) (rhs E) (label gap var) (r*t)) :
        Forest.mass (label gap var k) ≤ 2 := by
      obtain ⟨hk, ht⟩ := (Forest.mem_kept _ _ _).mp hk
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      exact (mass_sub _ _).trans (Nat.add_le_add
        (hgap _ hu.le _) (hvar _ hu.le (usesFresh E gap var _ ht)))
    let i := first E h
    have conn := recorded E t (E t i).1 (E t i).2 (first_spec E h)
    exact (mass_sub _ _).trans (Nat.add_le_add (hgap _ le_rfl i)
      (Forest.diff_mass _ _ _ labels conn))

omit [Fintype I] in
/-- Apart from already kept auxiliary edges, a cross-pair expression
requires at most one additional gap from its own batch. -/
theorem expression_local (t : ℕ) :
    ∃ i : Fin r, ∀ j : I, gap t i j = 0 →
      (FreshBatch (relation E t) (E t) → var t j = 0) →
      (∀ k ∈ Forest.kept (lhs E) (rhs E) (label gap var) (r*t), label gap var k j = 0) →
      expression E gap var t j = 0 := by
  by_cases h : FreshBatch (relation E t) (E t)
  · refine ⟨0, fun j _ hv _ => ?_⟩
    simp [expression,h,hv h]
  · refine ⟨first E h,?_⟩
    intro j hj _ hk
    have zero := Forest.untouched (lhs E) (rhs E) (label gap var) j (r*t)
      (fun k lt tk => hk k ((Forest.mem_kept _ _ _).mpr ⟨lt,tk⟩))
    simp [expression,h,hj,zero]

end XYSort.Auxiliary
end

-- Solutions.HeavyExpressions
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {M n q r K : ℕ} [NeZero r] {tag : Fin M → Fin q}
    {P Q : Fin M → IndexPair n}
namespace Batches
variable (B : Batches tag P Q r K)
theorem degree (k : Fin K)
    (hP : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hQ : ∀ i j, tag i = tag j → Q i = Q j → i = j) (v : Vertex n) :
    (univ.filter fun i => (B.auxPair k i).1 = v).card +
    (univ.filter fun i => (B.auxPair k i).2 = v).card ≤ 2 := by
  have ht (i j) := (B.same_tag k i).trans (B.same_tag k j).symm
  exact complement_degree (P ∘ B.occ k) (Q ∘ B.occ k) (B.b k) (B.c k)
    (fun j => (false,B.b k,j) : Fin n → Vertex n) (fun j => (false,B.c k,j))
    (fun _ _ h => congrArg (fun z => z.2.2) h) (fun _ _ h => congrArg (fun z => z.2.2) h)
    (fun i j h => B.inj k (hP _ _ (ht i j) h)) (fun i j h => B.inj k (hQ _ _ (ht i j) h))
    (fun i j => (B.same_P k i).trans (B.same_P k j).symm)
    (fun i j => (B.same_Q k i).trans (B.same_Q k j).symm) v

section nonempty
variable [NeZero K]
theorem batch_val (k : Fin K) : batch k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

theorem batch_le (k : Fin K) (t : ℕ) (ht : t ≤ k.val) : batch t ≤ k :=
  (Nat.mod_le t K).trans ht

theorem fresh_card
    (hP : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hQ : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    B.fresh.card * r ≤ 8*n*Nat.log 2 (4*n) := by
  have sub : B.fresh.image Fin.val ⊆ (range K).filter fun t =>
      FreshBatch (Auxiliary.relation B.auxEdges t) (B.auxEdges t) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr k.isLt,(mem_filter.mp hk).2⟩
  have size := Auxiliary.count (T := K) B.auxEdges (fun t _ => B.degree (batch t) hP hQ)
  rw [vertex_card,show 2 * (4*n) = 8*n by ring] at size
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (Nat.mul_le_mul_right r (card_le_card sub)).trans size

omit [NeZero K] in
theorem unit_mass (x : MixedCoord n M K) : Forest.mass (unit x) ≤ 1 := by
  unfold Forest.mass
  rw [sum_eq_single x]
  · simp [unit]
  · intro i _ h; simp [unit,h]
  · simp

omit [NeZero K] in
theorem unit_value (w : MixedCoord n M K → ℝ) (x : MixedCoord n M K) :
    Forest.eval w (unit x) = w x := by
  simp [Forest.eval,unit]

omit [NeZero K] in
/-- The comparison gap is the shared cross sum plus the complementary edge
difference, using positive vertices for both endpoints of the latter. -/
theorem split_gap (a : Input n → ℝ) (k : Fin K) (i : Fin r) :
    gap P Q a (B.occ k i) = B.shared a k +
      (value a (B.auxPair k i).1 - value a (B.auxPair k i).2) := by
  unfold shared term
  rw [← B.same_P k i, ← B.same_Q k i]
  unfold auxPair complementBatch
  cases B.b k <;> cases B.c k <;> simp [value,gap,pairCoord] <;> ring

theorem expr_value (a : Input n → ℝ) (k : Fin K) :
    Forest.eval (mixedWeight P Q a (B.shared a)) (B.expr k) = B.shared a k := by
  have h := Auxiliary.expression_value B.auxEdges B.gapUnit freshVar k.val
    (mixedWeight P Q a (B.shared a)) (value a) (fun t => B.shared a (batch t))
    (by
      intro t _ i
      rw [gapUnit,unit_value]
      exact B.split_gap a (batch t) i)
    (by
      intro t _ _
      rw [freshVar,unit_value]
      rfl)
  rw [batch_val] at h
  exact h

theorem expr_mass (k : Fin K) : Forest.mass (B.expr k) ≤ 1 + 8*n := by
  have h := Auxiliary.expression_mass B.auxEdges B.gapUnit freshVar k.val
    (fun _ _ _ => unit_mass _) (fun _ _ _ => unit_mass _)
  rw [vertex_card,show 4*n*2 = 8*n by ring] at h
  exact h

theorem expr_input (k : Fin K) (x : Input n) :
    B.expr k (.inl (.inl x)) = 0 := by
  apply Auxiliary.expression_support
  · intro u _ i
    simp [gapUnit,unit]
  · intro u _ _
    simp [freshVar,unit]

theorem expr_var (k : Fin K) (x : Fin K) (hx : x ∉ B.fresh) :
    B.expr k (.inl (.inr x)) = 0 := by
  apply Auxiliary.expression_support
  · intro u _ i
    simp [gapUnit,unit]
  · intro u hu hf
    have hne : x ≠ batch u := by
      rintro rfl
      apply hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rwa [show (batch u : Fin K).val = u from Nat.mod_eq_of_lt (hu.trans_lt k.isLt)]
    simp [freshVar,unit,hne]

theorem expr_time (k : Fin K) (j : Fin M) (hj : B.endTime k < j) :
    B.expr k (.inr j) = 0 := by
  apply Auxiliary.expression_support
  · intro u hu i
    have hne := ((B.le_end _ i).trans (B.mono (batch_le k u hu))).trans_lt hj
    simp [gapUnit,unit,hne.ne']
  · intro u _ _
    simp [freshVar,unit]

theorem retained_card : B.retainedGaps.card ≤ 4*n := by
  have h := Forest.kept_count (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit freshVar) (r*K)
  rw [vertex_card] at h
  exact card_image_le.trans ((Nat.le_add_right _ _).trans h)

/-- Each expression uses at most one gap besides the gaps from retained
auxiliary edges. Those edges are shared across the entire construction. -/
theorem expr_local (k : Fin K) :
    ∃ j, ∀ i, i ∉ B.retainedGaps → i ≠ j → B.expr k (.inr i) = 0 := by
  obtain ⟨s,hs⟩ := Auxiliary.expression_local B.auxEdges B.gapUnit freshVar k.val
  refine ⟨B.occ k s,?_⟩
  intro i hi hne
  refine hs _ ?_ ?_ ?_
  · simp [gapUnit,unit,batch_val,hne]
  · intro _
    simp [freshVar,unit]
  · intro j hj
    obtain ⟨lt,taken⟩ := (Forest.mem_kept _ _ _).mp hj
    have hmem : j ∈ B.auxKept K :=
      (Forest.mem_kept _ _ _).mpr
        ⟨lt.trans_le (Nat.mul_le_mul_left r k.isLt.le),taken⟩
    have hne' : i ≠ B.edgeTime j :=
      fun h => hi (h.symm ▸ mem_image_of_mem _ hmem)
    unfold edgeTime at hne'
    simp [Auxiliary.label,gapUnit,freshVar,unit,hne']

include B in
theorem data_nonempty
    (hp : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hq : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    ∃ D : HeavyData n M K, HeavyOK tag P Q r D := by
  have chooseBatch (t : Fin M) : ∃ k : Fin K, ¬ LightAt tag P Q r t →
      B.endTime k ≤ t ∧
      pairCoord (B.b k) (P t) = pairCoord (B.b k) (P (B.occ k 0)) ∧
      pairCoord (B.c k) (Q t) = pairCoord (B.c k) (Q (B.occ k 0)) := by
    by_cases ht : LightAt tag P Q r t
    · exact ⟨0,fun h => (h ht).elim⟩
    obtain ⟨k,hk,_,hb,hc⟩ := B.cover t ht
    exact ⟨k,fun _ => ⟨hk,hb,hc⟩⟩
  choose pick hpick using chooseBatch
  refine ⟨⟨B.fresh,B.retainedGaps,B.b ∘ pick,B.c ∘ pick,B.expr ∘ pick,B.shared⟩,
    B.fresh_card hp hq,B.retained_card,?_⟩
  intro t ht
  obtain ⟨hk,hb,hc⟩ := hpick t ht
  refine ⟨B.expr_mass _, B.expr_input _, B.expr_var _,
    fun j hj => B.expr_time _ _ (hk.trans_lt hj), B.expr_local _, ?_⟩
  intro a
  dsimp only [Function.comp_apply]
  rw [B.expr_value]
  unfold shared term
  rw [hb,hc]

end nonempty
end Batches
/-- Section 4.3. One shared collection of auxiliary variables and retained
gaps suffices for all repeated comparisons. The empty-batch case includes
an empty comparison list. -/
theorem heavy_data (B : Batches tag P Q r K)
    (hp : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hq : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    ∃ D : HeavyData n M K, HeavyOK tag P Q r D := by
  by_cases hK : K = 0
  · subst K
    refine ⟨⟨∅,∅,fun _ => false,fun _ => false,0,0⟩, by simp, by simp, ?_⟩
    intro t ht
    obtain ⟨k,_⟩ := B.cover t ht
    exact Fin.elim0 k
  · have : NeZero K := ⟨hK⟩
    exact B.data_nonempty hp hq

end XYSort.Cross
end

-- Solutions.LightReduction
section
namespace XYSort
open Finset Filter Signed Blocks
/-- Non-vacuity of the integer subproblems. This only proves existence,
with no bound on the effort of finding the feasible real vector. -/
theorem integer_margin {m q : ℕ} (F : Fin m → Fin q → ℝ) (x : Fin q → ℝ)
    (hx : ∀ i, 1 ≤ ∑ j, F i j * x j) :
    ∃ y : Fin q → ℤ, ∀ i, 1 ≤ ∑ j, F i j * (y j : ℝ) := by
  let T := ∑ i, ∑ j, |F i j|
  let R := 2 + (q:ℝ) + T
  have ht : 0 ≤ T := by unfold T; positivity
  have hr : 2 ≤ R := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hq : (q:ℝ) ≤ R := by unfold R; linarith
  have hF (i j) : |F i j| ≤ R := by
    have le : |F i j| ≤ T :=
      (single_le_sum (f := fun k => |F i k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
       (single_le_sum (f := fun l => ∑ k, |F l k|) (fun l _ => by positivity) (mem_univ i))
    unfold R
    linarith [Nat.cast_nonneg (α := ℝ) q]
  let y := fun j => ⌊R^10 * x j⌋
  have hy (j) : |(y j : ℝ) - R^10 * x j| ≤ 1 := by
    unfold y
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le (R^10*x j),Int.lt_floor_add_one (R^10*x j)])
  have low : 1 ≤ R^6 := one_le_pow₀ (by linarith)
  have small : 1 / (2*R^6) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*R^6)).mpr (by linarith)
  exact ⟨y,fun i => rounding F x y R hr hq hF hy i (small.trans (hx i))⟩

namespace Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {D : Family M}
theorem Reduces.exact_solution (h : D.Reduces P Q) :
    ∃ x : D.Assignment, ∀ i, D.errors x i = ∅ := by
  choose u hu using h.feasible
  choose y hy using fun i => integer_margin (D.mat i) (u i) (hu i)
  refine ⟨y,?_⟩
  intro i
  apply eq_empty_of_forall_notMem
  intro j hj
  exact (not_lt_of_ge (hy i j)) (mem_filter.mp hj).2

theorem uniform_solve : ∀ᶠ n : ℕ in atTop,
    ∀ M ≤ n^2, ∀ (D : Family M) (P Q : Fin M → IndexPair n), D.Reduces P Q → D.Solves P Q := by
  filter_upwards [all_block_samples,eventually_ge_atTop 16] with n samples hn
  intro M hM D P Q h
  have hH := (digit_params hn).1
  obtain ⟨B,prob,ok⟩ := samples D.ℓ (Hpar n) (h.number.trans hM) hH D.m D.q
    h.positive (h.size.trans hM) h.colpos D.mat
  refine ⟨h,?_,B,prob,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := h.exact_solution
    exact ⟨x,fun i => by simp [hx,sampleErrors]⟩
  intro y hy x few
  have le : Hpar n * (∑ i, (D.errors x i).card) ≤ M :=
    (ok y hy (fun i j => (x i j : ℝ)) few).trans h.size
  obtain ⟨A,B,hA,hB,ok',loss⟩ := h.reconstruct x
  rw [Nat.mul_comm] at le
  exact ⟨A,B,hA,hB,ok',loss.trans (Nat.add_le_add_left ((Nat.le_div_iff_mul_le hH).mpr le) _)⟩

end Family
end XYSort
end

-- Solutions.MixedSystem
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {X : RoundTape n}
theorem mixed_size (hn : 16 ≤ n) (h : HeavyOK tag P Q (lightR n) D)
    (vol : selection_size X < volumeLimit n) {G : Finset (Fin M)} (hg : G.card ≤ 12*n) :
    (sources D X).card < sourceLimit n ∧ (sources D X).card + Fintype.card G < n^50 := by
  have cap : (sources D X).card ≤ (selected X).card + D.U.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hr : 0 < lightR n := Nat.succ_pos _
  refine ⟨cap.trans_lt (Nat.add_lt_add_of_lt_of_le ((selected_card X).trans_lt vol)
    ((Nat.le_div_iff_mul_le hr).mpr h.size)),?_⟩
  have h1 : (selected X).card ≤ 2*n := by
    simpa [Input,Fintype.card_prod] using card_le_univ (selected X)
  have h2 : D.U.card ≤ 8*n*(4*n) :=
    (Nat.le_mul_of_pos_right _ hr).trans (h.size.trans
      (Nat.mul_le_mul_left _ (Nat.log_le_self _ _)))
  have h3 := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 4 ≤ 50)
  rw [Fintype.card_coe]
  have h4 : 256*n^2 ≤ n^4 := by
    rw [show n^4 = n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 256 ≤ 16^2).trans (Nat.pow_le_pow_left hn 2))
  nlinarith

theorem build_system (hn : 16 ≤ n) (h : HeavyOK tag P Q (lightR n) D)
    (vol : selection_size X < volumeLimit n) {E : Finset (Fin M)}
    (loss : E.card ≤ 2 * groupLoss n (matchingCount n))
    (con : ∀ l r : ℕ → Vertex n, (∀ i, LightAt tag P Q (lightR n) i → Requested P Q X l r i) →
          ∀ i ∉ E, LightAt tag P Q (lightR n) i → LightPaired P Q l r i) :
    ∃ (good G : Finset (Fin M)) (Φ : Input n → MixedCoord n M K → ℤ),
      System P Q D X good G Φ := by
  classical
  obtain ⟨l,r,lab,s⟩ := mixed_schedule (by omega) h X
  let Φ := formula (Forest.scan l r lab (4*M))
  obtain ⟨G,hg,ins,gaps⟩ := s.support h
  obtain ⟨inputs,size⟩ := mixed_size hn h vol hg
  let good := univ \ E
  have both (i : Fin M) (hi : i ∈ good) : LightPaired P Q l r i ∨ HeavyPaired P Q D l r i :=
    (Classical.em (LightAt tag P Q (lightR n) i)).imp
      (con l r s.1 i (mem_sdiff.mp hi).2) (s.2.1 i)
  have rows (i) (hi : i ∈ good) := s.row_spec hn i (both i hi)
  refine ⟨good,G,Φ,?_,hg,s.formula_mass hn,inputs,size,ins,gaps,?_,?_,?_⟩
  · simp only [good,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G i ins gaps]
    exact (rows i hi).1
  · intro i hi j hj
    exact le_of_not_gt (fun e => hj ((rows i hi).2.1 _ e))
  · intro i hi a
    rw [compact_identity P Q Φ _ G i ins gaps]
    exact (rows i hi).2.2 a



end XYSort.Cross
end

section
open XYSort XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {X : RoundTape n}
/-- Sections 4 and 5 for an arbitrary list of matching comparisons in
positive, nondecreasing gap order. Sampling the rows is conditional on
the first random tape, and the guarantee is uniform in the solver output. -/
theorem solution :
    ∀ᶠ n : ℕ in atTop, ∀ M ≤ n^2,
      ∀ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, ∀ a : Input n → ℝ, (∀ i, 0 < gap P Q a i) → Monotone (gap P Q a) →
          ∃ F : Family M, Encoded P Q X D F ∧ F.Solves P Q := by
  filter_upwards [mixed_light,Family.uniform_solve,eventually_ge_atTop 16,
    eventually_polylog 29 1 (by decide)] with n light solve hn he
  intro M hm tag P Q hp hq
  let _ : NeZero (lightR n) := ⟨(Nat.succ_pos _).ne'⟩
  obtain ⟨K,⟨batch⟩⟩ := batches tag P Q (lightR n)
  obtain ⟨D,hD⟩ := heavy_data batch hp hq
  have ep : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have bound : matchingCount n ≤ n := by rw [pow_one] at he; unfold matchingCount; omega
  obtain ⟨B,prob,ok⟩ := light M _ bound tag P Q hp hq
  refine ⟨K,D,hD,B,prob,?_⟩
  intro X hx a pos mono
  obtain ⟨vol,E,loss,con⟩ := ok X hx
  obtain ⟨good,G,Φ,s⟩ := build_system hn hD vol loss con
  obtain ⟨hH,hk,_⟩ := digit_params hn
  let g := compactInputs P Q Φ (sources D X)
  let c := compactGaps P Q Φ G
  have mass (i) (hi : i ∈ good) : Forest.mass (c i) ≤ n^4 :=
    (Nat.le_add_left _ _).trans (s.mass i hi)
  obtain ⟨A,hA⟩ := partition_comparisons (n := n) (a := digitRounds) (by omega) hH (by decide) hk
    good (gap P Q a) (Subtype.val : G → Fin M) g c (Sum.elim a (D.w a) ∘ coordOf (sources D X))
    s.size mono (fun i _ => pos i) (fun i => pos i)
    (fun i hi => (Nat.le_add_right _ _).trans (s.mass i hi)) mass s.causal
    (fun i hi => s.identity i hi a)
  obtain ⟨F,ofplan,red⟩ := reduce_plan (by omega) s.loss hA s.size mass s.causal
    (model_lists P Q Φ (sources D X) G)
  exact ⟨F,⟨good,G,Φ,s,A,hA,ofplan⟩,solve M hm F P Q red⟩
end
