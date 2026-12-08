-- Prove2me | solution 1 for CityIndiff.rss_storage
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:10.039942+00:00
-- url     : https://prove2.me/submissions/a50636a9-ea35-4553-84cb-ab6a7d98107d

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

namespace CityIndiff
namespace Sol

/-! ## Averages -/

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem prob_eq_avg {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avg (fun x => if E x then (1:ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm (Fintype.card Y : ℝ)]

theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg f - avg g = avg (fun x => f x - g x) := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem abs_avg_le {X : Type*} [Fintype X] (f : X → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, |f x| ≤ ε) : |avg f| ≤ ε := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0, hε]
  · have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, ε := Finset.sum_le_sum (fun x _ => h x)
      _ = ε * Fintype.card X := by simp [mul_comm]

theorem prob_congr_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (E : Y → Prop) :
    prob (fun x => E (e x)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact_mod_cast (Finset.card_equiv e (by intro x; simp)).trans rfl

theorem prob_nonneg {X : Type*} [Fintype X] (E : X → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

/-! ## Oracle programs -/

namespace OC
open OComp

variable {Q R α β γ : Type}

@[simp] theorem bind_ret (a : α) (g : α → OComp Q R β) : (OComp.ret a).bind g = g a := rfl
@[simp] theorem bind_query (q : Q) (k : R → OComp Q R α) (g : α → OComp Q R β) :
    (OComp.query q k).bind g = .query q (fun r => (k r).bind g) := rfl

theorem eval_bind (O : Q → R) (A : OComp Q R α) (g : α → OComp Q R β) :
    (A.bind g).eval O = (g (A.eval O)).eval O := by
  induction A with
  | ret a => rfl
  | query q k ih => exact ih (O q)

theorem eval_map (O : Q → R) (A : OComp Q R α) (g : α → β) :
    (A.map g).eval O = g (A.eval O) := by
  unfold OComp.map; rw [eval_bind]; rfl

theorem bind_assoc (A : OComp Q R α) (f : α → OComp Q R β) (g : β → OComp Q R γ) :
    (A.bind f).bind g = A.bind (fun a => (f a).bind g) := by
  induction A with
  | ret a => rfl
  | query q k ih => simp only [bind_query, ih]

theorem sim_bind {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (A : OComp Q R α)
    (g : α → OComp Q R β) (s : S) :
    (A.bind g).sim h s = (A.sim h s).bind (fun p => (g p.1).sim h p.2) := by
  induction A generalizing s with
  | ret a => simp [OComp.sim]
  | query q k ih =>
    simp only [bind_query, OComp.sim, bind_assoc, ih]

theorem costLE_mono (c : Q → ℕ) (A : OComp Q R α) {n m : ℕ} (h : A.costLE c n) (hnm : n ≤ m) :
    A.costLE c m := by
  induction A generalizing n m with
  | ret a => trivial
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨le_trans h1 hnm, fun r => ih r (h2 r) (Nat.sub_le_sub_right hnm _)⟩

theorem costLE_bind (c : Q → ℕ) (A : OComp Q R α) (g : α → OComp Q R β) {n m : ℕ}
    (hA : A.costLE c n) (hg : ∀ a, (g a).costLE c m) : (A.bind g).costLE c (n + m) := by
  induction A generalizing n with
  | ret a => exact costLE_mono c _ (hg a) (Nat.le_add_left _ _)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hA
    refine ⟨le_trans h1 (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h2 r)
    rwa [Nat.sub_add_comm h1]

theorem costLE_map (c : Q → ℕ) (A : OComp Q R α) (g : α → β) {n : ℕ}
    (hA : A.costLE c n) : (A.map g).costLE c n := by
  have := costLE_bind c A (fun a => OComp.ret (g a)) (m := 0) hA (fun _ => trivial)
  simpa [OComp.map] using this

end OC

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

/-! ## Resampling one coordinate of a uniform function -/

theorem avg_update {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (x : X)
    (h : (X → Y) → ℝ) :
    avg (fun p : (X → Y) × Y => h (Function.update p.1 x p.2)) = avg h := by
  let e : (X → Y) × Y ≃ (X → Y) × Y :=
    { toFun := fun p => (Function.update p.1 x p.2, p.1 x)
      invFun := fun p => (Function.update p.1 x p.2, p.1 x)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hs : ∑ p : (X → Y) × Y, h (Function.update p.1 x p.2) =
      ∑ p : (X → Y) × Y, h p.1 := by
    exact Fintype.sum_equiv e _ _ (fun p => rfl)
  unfold avg
  rw [hs, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | hpos
  · have : Fintype.card (X → Y) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      have : IsEmpty Y := Fintype.card_eq_zero_iff.mp h0
      exact ⟨fun f => isEmptyElim (f x)⟩
    simp [this]
  · have hc : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_comm (Fintype.card (X → Y) : ℝ), mul_div_mul_left _ _ hc]

theorem avg_fresh {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (x : X)
    (Ψ : Y → (X → Y) → ℝ) (hinv : ∀ y g y', Ψ y (Function.update g x y') = Ψ y g) :
    avg (fun g => Ψ (g x) g) = avg (fun y => avg (fun g => Ψ y g)) := by
  rw [← avg_update x (fun g => Ψ (g x) g)]
  simp only [Function.update_self, hinv]
  rw [avg_prod, avg_comm]

theorem avg_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-! ## Logs -/

section Log
variable {K V : Type} [DecidableEq K]

theorem logFind_append (L L2 : List (K × V)) (k : K) :
    logFind (L ++ L2) k = match logFind L k with
      | some y => some y
      | none => logFind L2 k := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, logFind]
    split_ifs <;> simp [ih]

theorem logFind_append_some {L : List (K × V)} {k : K} {y : V} (h : logFind L k = some y)
    (L2 : List (K × V)) : logFind (L ++ L2) k = some y := by
  rw [logFind_append, h]

theorem logFind_append_none {L : List (K × V)} {k : K} (h : logFind L k = none)
    (L2 : List (K × V)) : logFind (L ++ L2) k = logFind L2 k := by
  rw [logFind_append, h]

theorem logFind_single (x k : K) (y : V) :
    logFind [(x, y)] k = if x = k then some y else none := by
  simp [logFind]

end Log

/-! ## Generic lazily sampling simulators -/

variable {X Y M Z : Type} [DecidableEq X]

/-- The value of `g` overridden by a log. -/
def ov (L : List (X × Y)) (g : X → Y) (x : X) : Y := (logFind L x).getD (g x)

/-- A generic lazily answering simulator: log lookup; a query completing some message gets
`gz (F m) (ρ q)`; otherwise `ρ q`. -/
noncomputable def lazyStep (Comp : List (X × Y) → M → X → Prop) (gz : Z → Y → Y)
    (ρ : X → Y) (log : List (X × Y)) (q : X) : OComp M Z (Y × List (X × Y)) := by
  classical
  exact match logFind log q with
    | some y => .ret (y, log)
    | none =>
      if h : ∃ m, Comp log m q then
        .query (Classical.choose h) (fun z => .ret (gz z (ρ q), log ++ [(q, gz z (ρ q))]))
      else .ret (ρ q, log ++ [(q, ρ q)])

/-- Requirements on the completion predicate. -/
structure CompOK (Comp : List (X × Y) → M → X → Prop) : Prop where
  mono : ∀ L m q e, Comp L m q → logFind L e.1 = none → Comp (L ++ [e]) m q
  func : ∀ L m q q', Comp L m q → Comp L m q' → q = q'

/-- Messages already consumed by a log. -/
def Cons (Comp : List (X × Y) → M → X → Prop) (L : List (X × Y)) (m : M) : Prop :=
  ∃ q, (logFind L q).isSome ∧ Comp L m q

theorem cons_mono {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp) {L : List (X × Y)}
    {e : X × Y} (he : logFind L e.1 = none) {m : M} (h : Cons Comp L m) :
    Cons Comp (L ++ [e]) m := by
  obtain ⟨q, hq, hc⟩ := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hq
  exact ⟨q, by rw [logFind_append_some hy]; rfl, hC.mono _ _ _ _ hc he⟩

theorem frame {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp) (gz : Z → Y → Y)
    {α : Type} (P : OComp X Y α) (L : List (X × Y)) (F F' : M → Z) (ρ ρ' : X → Y)
    (hF : ∀ m, ¬ Cons Comp L m → F m = F' m) (hρ : ∀ x, logFind L x = none → ρ x = ρ' x) :
    (P.sim (lazyStep Comp gz ρ) L).eval F = (P.sim (lazyStep Comp gz ρ') L).eval F' := by
  classical
  induction P generalizing L with
  | ret a => rfl
  | query x k ih =>
    simp only [OComp.sim]
    rcases hL : logFind L x with _ | y
    · have hρx := hρ x hL
      have keep : ∀ y', (∀ m, ¬ Cons Comp (L ++ [(x, y')]) m → F m = F' m) ∧
          (∀ x', logFind (L ++ [(x, y')]) x' = none → ρ x' = ρ' x') := by
        intro y'
        refine ⟨fun m hm => hF m (fun hc => hm (cons_mono hC hL hc)), fun x' hx' => ?_⟩
        rcases hL' : logFind L x' with _ | w
        · exact hρ x' hL'
        · rw [logFind_append_some hL'] at hx'; cases hx'
      by_cases h : ∃ m, Comp L m x
      · have hm : F (Classical.choose h) = F' (Classical.choose h) := by
          apply hF
          rintro ⟨q, hq, hc⟩
          have := hC.func _ _ _ _ hc (Classical.choose_spec h)
          subst this
          rw [hL] at hq; cases hq
        simp only [lazyStep, hL, dif_pos h, OC.bind_query, OC.bind_ret, OComp.eval, hm, hρx]
        exact ih _ _ (keep _).1 (keep _).2
      · simp only [lazyStep, hL, dif_neg h, OC.bind_ret, hρx]
        exact ih _ _ (keep _).1 (keep _).2
    · simp only [lazyStep, hL, OC.bind_ret]
      exact ih _ _ hF hρ


section Main
variable [Fintype X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]

theorem pair_fresh_ρ (x : X) (Ψ : Y → (M → Z) × (X → Y) → ℝ)
    (hinv : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ)) :
    avg (fun p : (M → Z) × (X → Y) => Ψ (p.2 x) p) = avg (fun y => avg (fun p => Ψ y p)) := by
  rw [avg_prod]
  simp only
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => Ψ (ρ x) (F, ρ))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ y (F, ρ)))) from
    funext fun F => avg_fresh x (fun y ρ => Ψ y (F, ρ)) (fun y g y' => hinv y F g y')]
  rw [avg_comm]
  congr 1; ext y; rw [avg_prod]

theorem pair_fresh_both (gz : Z → Y → Y)
    (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    (m : M) (x : X) (Ψ : Y → (M → Z) × (X → Y) → ℝ)
    (hinvF : ∀ y F ρ z, Ψ y (Function.update F m z, ρ) = Ψ y (F, ρ))
    (hinvρ : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ)) :
    avg (fun p : (M → Z) × (X → Y) => Ψ (gz (p.1 m) (p.2 x)) p) =
      avg (fun y => avg (fun p => Ψ y p)) := by
  rw [avg_prod]
  simp only
  -- resample ρ at x
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => Ψ (gz (F m) (ρ x)) (F, ρ))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ (gz (F m) y) (F, ρ)))) from
    funext fun F => avg_fresh x (fun y ρ => Ψ (gz (F m) y) (F, ρ))
      (fun y g y' => hinvρ _ F g y')]
  -- resample F at m
  rw [avg_fresh m (fun z F => avg (fun y => avg (fun ρ => Ψ (gz z y) (F, ρ))))
    (fun z F z' => by simp only [hinvF])]
  -- rearrange
  rw [avg_comm]
  have h1 : ∀ F : M → Z, avg (fun z : Z => avg (fun y : Y => avg (fun ρ : X → Y =>
      Ψ (gz z y) (F, ρ)))) = avg (fun ρ => avg (fun y => Ψ y (F, ρ))) := by
    intro F
    rw [show (fun z : Z => avg (fun y : Y => avg (fun ρ : X → Y => Ψ (gz z y) (F, ρ)))) =
        (fun z => avg (fun ρ => avg (fun y => Ψ (gz z y) (F, ρ)))) from
      funext fun z => avg_comm _]
    rw [avg_comm]
    congr 1; ext ρ
    rw [← avg_prod (fun p : Z × Y => Ψ (gz p.1 p.2) (F, ρ)), hgz (fun y => Ψ y (F, ρ))]
  simp only [h1]
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => avg (fun y => Ψ y (F, ρ)))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ y (F, ρ)))) from funext fun F => avg_comm _]
  rw [avg_comm]
  congr 1; ext y; rw [avg_prod]

theorem ov_snoc (L : List (X × Y)) (g : X → Y) (x : X) (y : Y) (hL : logFind L x = none) :
    ov (L ++ [(x, y)]) g = Function.update (ov L g) x y := by
  funext x'
  unfold ov
  rcases hx : logFind L x' with _ | w
  · rw [logFind_append_none hx, logFind_single]
    by_cases hxx : x = x'
    · subst hxx; simp
    · simp [hxx, Ne.symm hxx, hx]
  · rw [logFind_append_some hx]
    have : x' ≠ x := by rintro rfl; rw [hL] at hx; cases hx
    simp [this, hx]

omit [Fintype X] [Fintype Y] in
theorem ov_none (L : List (X × Y)) (g : X → Y) (x : X) (hL : logFind L x = none) :
    ov L g x = g x := by simp [ov, hL]

theorem ov_snoc_update (L : List (X × Y)) (g : X → Y) (x : X) (y y' : Y)
    (hL : logFind L x = none) :
    ov (L ++ [(x, y)]) (Function.update g x y') = ov (L ++ [(x, y)]) g := by
  rw [ov_snoc L _ x y hL, ov_snoc L _ x y hL]
  funext x'
  by_cases hxx : x' = x
  · subst hxx; simp
  · simp only [Function.update_of_ne hxx, ov]

theorem lazy_main [Nonempty Z] {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp)
    (gz : Z → Y → Y) (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    {α : Type} (φ : α → ℝ) (P : OComp X Y α) (L : List (X × Y)) :
    avg (fun g : X → Y => φ (P.eval (ov L g))) =
      avg (fun p : (M → Z) × (X → Y) =>
        φ (((P.sim (lazyStep Comp gz p.2) L).eval p.1).1)) := by
  classical
  induction P generalizing L with
  | ret a =>
    simp only [OComp.eval, OComp.sim]
    rw [avg_prod]
    exact (avg_const (X := M → Z) _).symm
  | query x k ih =>
    rcases hL : logFind L x with _ | y
    · -- fresh query
      have hlhs : avg (fun g : X → Y => φ ((OComp.query x k).eval (ov L g))) =
          avg (fun y => avg (fun g : X → Y => φ ((k y).eval (ov (L ++ [(x, y)]) g)))) := by
        rw [← avg_fresh x (fun y g => φ ((k y).eval (ov (L ++ [(x, y)]) g)))
          (fun y g y' => by simp only [ov_snoc_update L g x y y' hL])]
        congr 1; ext g
        simp only [OComp.eval, ov_none L g x hL]
        rw [ov_snoc L g x _ hL, ← ov_none L g x hL, Function.update_eq_self]
      rw [hlhs]
      simp only [ih]
      -- the hybrid side
      let Ψ : Y → (M → Z) × (X → Y) → ℝ := fun y p =>
        φ (((k y).sim (lazyStep Comp gz p.2) (L ++ [(x, y)])).eval p.1).1
      have hkeys : ∀ y x', logFind (L ++ [(x, y)]) x' = none → x' ≠ x := by
        intro y x' h hxx; subst hxx
        rw [logFind_append_none hL, logFind_single] at h; simp at h
      have hinvρ : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ) := by
        intro y F ρ y'
        simp only [Ψ]
        rw [frame hC gz (k y) (L ++ [(x, y)]) F F (Function.update ρ x y') ρ (fun _ _ => rfl)
          (fun x' hx' => Function.update_of_ne (hkeys y x' hx') _ _)]
      by_cases h : ∃ m, Comp L m x
      · have hinvF : ∀ y F ρ z, Ψ y (Function.update F (Classical.choose h) z, ρ) =
            Ψ y (F, ρ) := by
          intro y F ρ z
          simp only [Ψ]
          rw [frame hC gz (k y) (L ++ [(x, y)]) (Function.update F (Classical.choose h) z) F ρ ρ
            (fun m hm => ?_) (fun _ _ => rfl)]
          apply Function.update_of_ne
          rintro rfl
          apply hm
          refine ⟨x, ?_, hC.mono _ _ _ _ (Classical.choose_spec h) hL⟩
          rw [logFind_append_none hL, logFind_single]; simp
        rw [← pair_fresh_both gz hgz (Classical.choose h) x Ψ hinvF hinvρ]
        congr 1; ext p
        simp only [Ψ, OComp.sim, lazyStep, hL, dif_pos h, OC.bind_query, OC.bind_ret,
          OComp.eval]
      · rw [← pair_fresh_ρ x Ψ hinvρ]
        congr 1; ext p
        simp only [Ψ, OComp.sim, lazyStep, hL, dif_neg h, OC.bind_ret]
    · -- logged query
      have : ∀ g, ov L g x = y := fun g => by simp [ov, hL]
      simp only [OComp.eval, this, OComp.sim, lazyStep, hL, OC.bind_ret]
      exact ih y L

end Main

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

variable {Q R α : Type}

/-- The list of queries made by a program run against `O`. -/
def qlist (O : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query q k => q :: qlist O (k (O q))

theorem qlist_length (O : Q → R) (P : OComp Q R α) (n : ℕ) (h : P.depthLE n) :
    (qlist O P).length ≤ n := by
  induction P generalizing n with
  | ret a => simp [qlist]
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h
    have h1' : 1 ≤ n := h1
    have := ih (O q) (n - 1) (h2 _)
    simp only [qlist, List.length_cons]
    omega

theorem eval_frame (O O' : Q → R) (P : OComp Q R α) (h : ∀ q ∈ qlist O P, O q = O' q) :
    P.eval O = P.eval O' ∧ qlist O P = qlist O' P := by
  induction P with
  | ret a => exact ⟨rfl, rfl⟩
  | query q k ih =>
    have hq : O q = O' q := h q (by simp [qlist])
    have := ih (O q) (fun q' hq' => h q' (by simp [qlist, hq']))
    simp only [OComp.eval, qlist, ← hq]
    exact ⟨this.1, by rw [this.2]⟩

theorem eval_update_of_not_mem [DecidableEq Q] (O : Q → R) (P : OComp Q R α) (m : Q) (z : R)
    (h : m ∉ qlist O P) :
    P.eval (Function.update O m z) = P.eval O ∧ qlist (Function.update O m z) P = qlist O P := by
  have := eval_frame O (Function.update O m z) P (fun q hq => by
    rw [Function.update_of_ne]; rintro rfl; exact h hq)
  exact ⟨this.1.symm, this.2.symm⟩

/-! ## More on averages -/

theorem avg_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem exists_le_avg {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ avg f := by
  by_contra h
  push Not at h
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have : ∑ x, avg f < ∑ x, f x := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun x _ => h x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  unfold avg at this
  rw [mul_div_cancel₀ _ hc.ne'] at this
  exact lt_irrefl _ this

theorem avg_indicator_le_card {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P]
    (s : Finset X) (h : ∀ x, P x → x ∈ s) :
    avg (fun x => if P x then (1:ℝ) else 0) ≤ s.card / Fintype.card X := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card (fun x hx => h x (by simpa using hx))

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_of (p : Prop) (h : p) : ind p = 1 := by unfold ind; simp [h]
theorem ind_of_not (p : Prop) (h : ¬ p) : ind p = 0 := by unfold ind; simp [h]
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := congrArg ind (propext h)

theorem avg_ind_le_card {X : Type*} [Fintype X] (P : X → Prop) (s : Finset X)
    (h : ∀ x, P x → x ∈ s) : avg (fun x => ind (P x)) ≤ s.card / Fintype.card X := by
  classical
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc ∑ x, ind (P x) ≤ ∑ x, (if x ∈ s then (1:ℝ) else 0) := Finset.sum_le_sum fun x _ => by
        by_cases hx : P x
        · rw [ind_of _ hx, if_pos (h x hx)]
        · rw [ind_of_not _ hx]; split_ifs <;> norm_num
    _ = s.card := by simp

variable {Mg S B St : Type} [Fintype Mg] [DecidableEq Mg] [Fintype S] [Nonempty S]
  [Fintype B] [Nonempty B]

theorem guess_bound (P : OComp Mg S (S × St)) (m : Mg) :
    avg (fun F : Mg → S => ind (m ∉ qlist F P ∧ (P.eval F).1 = F m)) ≤
      1 / Fintype.card S := by
  classical
  rw [← avg_update m]
  rw [avg_prod]
  have hb : ∀ F : Mg → S, avg (fun z : S =>
      ind (m ∉ qlist (Function.update F m z) P ∧
        (P.eval (Function.update F m z)).1 = Function.update F m z m)) ≤ 1 / Fintype.card S := by
    intro F
    let s := Finset.univ.filter (fun z : S => m ∉ qlist (Function.update F m z) P ∧
        (P.eval (Function.update F m z)).1 = Function.update F m z m)
    have h1 := avg_ind_le_card (fun z : S => m ∉ qlist (Function.update F m z) P ∧
        (P.eval (Function.update F m z)).1 = Function.update F m z m) s
        (fun z hz => by simp [s, hz])
    have hcard : s.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at ha hb
      have e := eval_frame (Function.update F m a) (Function.update F m b) P (fun q hq => by
        have : q ≠ m := by rintro rfl; exact ha.1 hq
        rw [Function.update_of_ne this, Function.update_of_ne this])
      rw [← ha.2, ← hb.2, e.1]
    refine h1.trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hcard
  exact (avg_mono hb).trans (le_of_eq (avg_const _))

omit [Fintype Mg] [DecidableEq Mg] [Nonempty B] in
theorem hit_bound (qS : ℕ) (fb : Mg → B) (L : List Mg) (hL : L.length ≤ qS) :
    avg (fun x : B => ind (∃ m ∈ L, fb m = x)) ≤ qS / Fintype.card B := by
  classical
  refine (avg_ind_le_card _ (L.map fb).toFinset (fun x ⟨m, hm, hx⟩ => by
    simp only [List.mem_toFinset, List.mem_map]; exact ⟨m, hm, hx⟩)).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have := (List.toFinset_card_le (L.map fb)).trans (by simp [hL] : (L.map fb).length ≤ qS)
  exact_mod_cast this

theorem core_bound (qS : ℕ) (P : S → OComp Mg S (S × St)) (hP : ∀ u, (P u).depthLE qS)
    (fb : Mg → B) (m1 m2 : B → Mg) (hne : ∀ x, m1 x ≠ m2 x) (h1 : ∀ x, fb (m1 x) = x)
    (h2 : ∀ x, fb (m2 x) = x) :
    avg (fun x : B => avg (fun F : Mg → S => ind (((P (F (m1 x))).eval F).1 = F (m2 x)))) ≤
      qS / Fintype.card B + 1 / Fintype.card S := by
  classical
  -- Step 1 and 2
  have step : ∀ x, avg (fun F : Mg → S => ind (((P (F (m1 x))).eval F).1 = F (m2 x))) ≤
      avg (fun p : (Mg → S) × S => ind (∃ m ∈ qlist p.1 (P p.2), fb m = x)) +
      avg (fun p : (Mg → S) × S => ind (m2 x ∉ qlist p.1 (P p.2) ∧
        ((P p.2).eval p.1).1 = p.1 (m2 x))) := by
    intro x
    rw [← avg_update (m1 x) (fun F : Mg → S => ind (((P (F (m1 x))).eval F).1 = F (m2 x)))]
    rw [← avg_add (fun p : (Mg → S) × S => ind (∃ m ∈ qlist p.1 (P p.2), fb m = x))]
    apply avg_mono
    intro p
    obtain ⟨F, u⟩ := p
    show ind (((P (Function.update F (m1 x) u (m1 x))).eval (Function.update F (m1 x) u)).1 =
        Function.update F (m1 x) u (m2 x)) ≤ ind (∃ m ∈ qlist F (P u), fb m = x) +
        ind (m2 x ∉ qlist F (P u) ∧ ((P u).eval F).1 = F (m2 x))
    rw [Function.update_self, Function.update_of_ne (hne x).symm]
    by_cases hh : ∃ m ∈ qlist F (P u), fb m = x
    · rw [ind_of _ hh]
      linarith [ind_le_one (((P u).eval (Function.update F (m1 x) u)).1 = F (m2 x)),
        ind_nonneg (m2 x ∉ qlist F (P u) ∧ ((P u).eval F).1 = F (m2 x))]
    · have hm1 : m1 x ∉ qlist F (P u) := fun hm => hh ⟨_, hm, h1 x⟩
      have hm2 : m2 x ∉ qlist F (P u) := fun hm => hh ⟨_, hm, h2 x⟩
      rw [ind_of_not _ hh, (eval_update_of_not_mem F (P u) (m1 x) u hm1).1, zero_add]
      exact le_of_eq (ind_congr ⟨fun h => ⟨hm2, h⟩, fun h => h.2⟩)
  refine (avg_mono step).trans ?_
  rw [avg_add (fun x => avg (fun p : (Mg → S) × S => ind (∃ m ∈ qlist p.1 (P p.2), fb m = x)))
    (fun x => avg (fun p : (Mg → S) × S => ind (m2 x ∉ qlist p.1 (P p.2) ∧
        ((P p.2).eval p.1).1 = p.1 (m2 x))))]
  apply add_le_add
  · rw [avg_comm (fun (x : B) (p : (Mg → S) × S) => ind (∃ m ∈ qlist p.1 (P p.2), fb m = x))]
    calc avg (fun p : (Mg → S) × S => avg (fun x : B => ind (∃ m ∈ qlist p.1 (P p.2), fb m = x)))
        ≤ avg (fun _ : (Mg → S) × S => (qS : ℝ) / Fintype.card B) :=
          avg_mono (fun p => hit_bound qS fb (qlist p.1 (P p.2)) (qlist_length _ _ _ (hP _)))
      _ = _ := avg_const _
  · calc avg (fun x : B => avg (fun p : (Mg → S) × S => ind (m2 x ∉ qlist p.1 (P p.2) ∧
        ((P p.2).eval p.1).1 = p.1 (m2 x))))
        ≤ avg (fun _ : B => 1 / (Fintype.card S : ℝ)) := avg_mono (fun x => by
          rw [avg_prod (fun p : (Mg → S) × S => ind (m2 x ∉ qlist p.1 (P p.2) ∧
            ((P p.2).eval p.1).1 = p.1 (m2 x)))]
          rw [avg_comm (fun (F : Mg → S) (u : S) => ind (m2 x ∉ qlist (F, u).1 (P (F, u).2) ∧
            ((P (F, u).2).eval (F, u).1).1 = (F, u).1 (m2 x)))]
          calc avg (fun u : S => avg (fun F : Mg → S => ind (m2 x ∉ qlist F (P u) ∧
                ((P u).eval F).1 = F (m2 x))))
              ≤ avg (fun _ : S => 1 / (Fintype.card S : ℝ)) :=
                avg_mono (fun u => guess_bound (P u) (m2 x))
            _ = _ := avg_const _)
      _ = _ := avg_const _

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

theorem prob_eq_avg_ind {X : Type*} [Fintype X] (E : X → Prop) :
    prob E = avg (fun x => ind (E x)) := by
  classical
  rw [prob_eq_avg]
  congr 1

theorem avg_const_le {X : Type} [Fintype X] (c : ℝ) (hc : 0 ≤ c) : avg (fun _ : X => c) ≤ c := by
  rcases isEmpty_or_nonempty X with h | h
  · unfold avg; simp [hc]
  · exact le_of_eq (avg_const c)

section
variable {S B : Type} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] {ℓ : ℕ}

def m1 (hℓ : 2 ≤ ℓ) (x : B) : Msg B ℓ := ⟨⟨0, by omega⟩, fun _ => x⟩
def m2 (hℓ : 2 ≤ ℓ) (y0 x : B) : Msg B ℓ := ⟨⟨1, by omega⟩, fun i => if i.val = 0 then x else y0⟩
def fb (m : Msg B ℓ) : B := m.2 0

/-- The length-extension distinguisher. -/
def extD (hℓ : 2 ≤ ℓ) (y0 x : B) : Dist (S × B) S (Msg B ℓ) S :=
  .query (.inl (m1 hℓ x)) (Sum.elim
    (fun u => .query (.inr (u, y0)) (Sum.elim (fun _ => .ret false)
      (fun v => .query (.inl (m2 hℓ y0 x)) (Sum.elim (fun w => .ret (decide (v = w)))
        (fun _ => .ret false)))))
    (fun _ => .ret false))

theorem extD_depth (hℓ : 2 ≤ ℓ) (y0 x : B) : (extD (S := S) hℓ y0 x).depthLE 3 := by
  refine ⟨by norm_num, fun r => ?_⟩
  rcases r with u | _
  · refine ⟨by norm_num, fun r' => ?_⟩
    rcases r' with _ | v
    · trivial
    · refine ⟨by norm_num, fun r'' => ?_⟩
      rcases r'' with w | _ <;> trivial
  · trivial

theorem extD_real (hℓ : 2 ≤ ℓ) (iv : S) (y0 x : B) (f : S × B → S) :
    realOut (mdC iv (Msg.toList (B := B) (ℓ := ℓ))) (extD hℓ y0 x) f = true := by
  simp [realOut, extD, OComp.eval, realO, mdC, Msg.toList, chain, m1, m2, List.ofFn_succ]

theorem extD_ideal (hℓ : 2 ≤ ℓ) (y0 x : B) (Sm : Sim (S × B) S (Msg B ℓ) S) (F : Msg B ℓ → S)
    (ω : Sm.Ω) :
    idealOut Sm (extD hℓ y0 x) F ω =
      decide (((Sm.step ω Sm.init (F (m1 hℓ x), y0)).eval F).1 = F (m2 hℓ y0 x)) := by
  simp only [idealOut, extD, OComp.sim, simH, OC.bind_query, OC.bind_ret, OComp.eval,
    Sum.elim_inl, OComp.map, OC.eval_bind, Sum.elim_inr]

end

theorem sol_md_not_indiff {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Nonempty B] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (iv : S) (qS : ℕ)
    (Sm : Sim (S × B) S (Msg B ℓ) S) (hS : ∀ ω st q, (Sm.step ω st q).depthLE qS) :
    ∃ D : Dist (S × B) S (Msg B ℓ) S, D.depthLE 3 ∧
      1 - (qS : ℝ) / Fintype.card B - 1 / Fintype.card S ≤
        advIndiff (mdC iv (Msg.toList (B := B) (ℓ := ℓ))) Sm D := by
  classical
  have : Nonempty S := ⟨iv⟩
  let y0 : B := Classical.arbitrary B
  let ideal : B → ℝ := fun x =>
    prob (fun p : (Msg B ℓ → S) × Sm.Ω => idealOut Sm (extD hℓ y0 x) p.1 p.2 = true)
  have hbound : avg ideal ≤ qS / Fintype.card B + 1 / Fintype.card S := by
    have e : ∀ x, ideal x = avg (fun ω : Sm.Ω => avg (fun F : Msg B ℓ → S =>
        ind (((Sm.step ω Sm.init (F (m1 hℓ x), y0)).eval F).1 = F (m2 hℓ y0 x)))) := by
      intro x
      simp only [ideal]
      rw [prob_eq_avg_ind, avg_prod, avg_comm]
      simp only [extD_ideal, decide_eq_true_eq]
    rw [show ideal = fun x => avg (fun ω : Sm.Ω => avg (fun F : Msg B ℓ → S =>
        ind (((Sm.step ω Sm.init (F (m1 hℓ x), y0)).eval F).1 = F (m2 hℓ y0 x)))) from funext e]
    rw [avg_comm]
    refine (avg_mono (fun ω => core_bound qS (fun u => Sm.step ω Sm.init (u, y0))
      (fun u => hS _ _ _) fb (m1 hℓ) (m2 hℓ y0) (fun x h => ?_) (fun x => rfl)
      (fun x => by simp [fb, m2]))).trans (avg_const_le _ (by positivity))
    have := congrArg (fun m : Msg B ℓ => m.1.val) h
    simp [m1, m2] at this
  obtain ⟨x, hx⟩ := exists_le_avg ideal
  refine ⟨extD hℓ y0 x, extD_depth hℓ y0 x, ?_⟩
  have hreal : prob (fun f : S × B → S =>
      realOut (mdC iv (Msg.toList (B := B) (ℓ := ℓ))) (extD hℓ y0 x) f = true) = 1 := by
    unfold prob
    simp only [extD_real, Finset.filter_true, Finset.card_univ]
    have : (Fintype.card (S × B → S) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  unfold advIndiff
  rw [hreal]
  have : ideal x = prob (fun p : (Msg B ℓ → S) × Sm.Ω => idealOut Sm (extD hℓ y0 x) p.1 p.2 = true) := rfl
  rw [← this]
  have := le_abs_self (1 - ideal x)
  linarith

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

section
variable {S B : Type}

theorem chain_append_eval (f : S × B → S) (l : List B) (c : B) (s : S) :
    (chain (l ++ [c]) s).eval f = f ((chain l s).eval f, c) := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem chain_depth (l : List B) (s : S) : (chain l s).depthLE l.length := by
  induction l generalizing s with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simp, fun r => ?_⟩
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact ih r

end

variable {S B St : Type} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype St]

/-- Multi-point update: replace `H` on the points `file ‖ c` by `v c`. -/
def updF {k : ℕ} (H : (Fin (k + 1) → B) → S) (file : Fin k → B) (v : B → S) :
    (Fin (k + 1) → B) → S :=
  fun m => if Fin.init m = file then v (m (Fin.last k)) else H m

omit [Fintype S] [DecidableEq S] [Fintype B] in
theorem updF_file {k : ℕ} (H : (Fin (k + 1) → B) → S) (file : Fin k → B) (v : B → S) (c : B) :
    updF H file v (fileMsg file c) = v c := by
  simp [updF, fileMsg, Fin.init_snoc, Fin.snoc_last]

omit [Fintype S] [DecidableEq S] [Fintype B] in
theorem updF_off {k : ℕ} (H : (Fin (k + 1) → B) → S) (file : Fin k → B) (v : B → S)
    (m : Fin (k + 1) → B) (h : Fin.init m ≠ file) : updF H file v m = H m := by
  simp [updF, h]

theorem avg_updF {k : ℕ} (file : Fin k → B) (h : ((Fin (k + 1) → B) → S) → ℝ) :
    avg (fun p : ((Fin (k + 1) → B) → S) × (B → S) => h (updF p.1 file p.2)) = avg h := by
  let e : ((Fin (k + 1) → B) → S) × (B → S) ≃ ((Fin (k + 1) → B) → S) × (B → S) :=
    { toFun := fun p => (updF p.1 file p.2, fun c => p.1 (fileMsg file c))
      invFun := fun p => (updF p.1 file p.2, fun c => p.1 (fileMsg file c))
      left_inv := fun p => by
        obtain ⟨H, v⟩ := p
        ext m
        · simp only [updF]
          split_ifs with hm
          · simp only [fileMsg]
            rw [← hm, Fin.snoc_init_self]
          · rfl
        · simp [updF_file]
      right_inv := fun p => by
        obtain ⟨H, v⟩ := p
        ext m
        · simp only [updF]
          split_ifs with hm
          · simp only [fileMsg]
            rw [← hm, Fin.snoc_init_self]
          · rfl
        · simp [updF_file] }
  have hs : ∑ p : ((Fin (k + 1) → B) → S) × (B → S), h (updF p.1 file p.2) =
      ∑ p : ((Fin (k + 1) → B) → S) × (B → S), h p.1 :=
    Fintype.sum_equiv e _ _ (fun p => rfl)
  unfold avg
  rw [hs, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  have : Nonempty (B → S) ∨ IsEmpty (B → S) := (isEmpty_or_nonempty _).symm
  rcases this with hn | he
  · have hc : (Fintype.card (B → S) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_comm (Fintype.card ((Fin (k + 1) → B) → S) : ℝ), mul_div_mul_left _ _ hc]
  · have : Fintype.card ((Fin (k + 1) → B) → S) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun H => he.false (fun c => H (fileMsg (fun _ => c) c))⟩
    simp [this]

/-- The `k`-block prefixes queried by the response stage, over all states and challenges. -/
noncomputable def qset {k : ℕ} (Bd : StorageAdv k B S St) (ω : Bd.Ω) (H : (Fin (k + 1) → B) → S) :
    Finset (Fin k → B) := by
  classical
  exact (Finset.univ : Finset (St × B)).biUnion
    (fun sc => ((qlist H (Bd.respond ω sc.1 sc.2)).map Fin.init).toFinset)

theorem qset_card {k : ℕ} (Bd : StorageAdv k B S St) (q : ℕ)
    (hq : ∀ ω st c, (Bd.respond ω st c).depthLE q) (ω : Bd.Ω) (H : (Fin (k + 1) → B) → S) :
    (qset Bd ω H).card ≤ Fintype.card St * Fintype.card B * q := by
  classical
  unfold qset
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ sc : St × B, ((qlist H (Bd.respond ω sc.1 sc.2)).map Fin.init).toFinset.card
      ≤ ∑ _sc : St × B, q := Finset.sum_le_sum fun sc _ =>
        (List.toFinset_card_le _).trans (by
          rw [List.length_map]; exact qlist_length _ _ _ (hq _ _ _))
    _ = _ := by simp [Fintype.card_prod]

theorem mem_qset {k : ℕ} (Bd : StorageAdv k B S St) (ω : Bd.Ω) (H : (Fin (k + 1) → B) → S)
    (st : St) (c : B) (m : Fin (k + 1) → B) (hm : m ∈ qlist H (Bd.respond ω st c)) :
    Fin.init m ∈ qset Bd ω H := by
  classical
  unfold qset
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  exact ⟨(st, c), m, hm, rfl⟩


theorem win_bound {k : ℕ} (Bd : StorageAdv k B S St) (ω : Bd.Ω) (file : Fin k → B)
    (H : (Fin (k + 1) → B) → S) :
    avg (fun v : B → S => ind (file ∉ qset Bd ω (updF H file v) ∧
      storageWin Bd (updF H file v) ω file)) ≤
      (Fintype.card St : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card B := by
  classical
  let P := fun v : B → S => file ∉ qset Bd ω (updF H file v) ∧
      storageWin Bd (updF H file v) ω file
  have h1 := avg_ind_le_card P (Finset.univ.filter P) (fun v hv => by simp [hv])
  refine h1.trans ?_
  rw [Fintype.card_fun, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter P).card ≤ (Finset.univ : Finset St).card := by
    apply Finset.card_le_card_of_injOn (fun v => (Bd.store ω file).eval (updF H file v))
    · intro v _; simp
    · intro v hv v' hv' hst
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, P] at hv hv'
      simp only at hst
      funext c
      have e1 := hv.2 c
      have e2 := hv'.2 c
      rw [updF_file] at e1 e2
      rw [← e1, ← e2, hst]
      refine (eval_frame _ _ _ (fun m hm => ?_)).1
      have hi : Fin.init m ≠ file := by
        intro h
        have hmem := mem_qset Bd ω (updF H file v) _ c m hm
        exact hv.1 (h ▸ hmem)
      rw [updF_off _ _ _ _ hi, updF_off _ _ _ _ hi]
  simpa using this

theorem sol_rss_main {k : ℕ} (q : ℕ) (Bd : StorageAdv k B S St)
    (hq : ∀ ω st c, (Bd.respond ω st c).depthLE q) :
    advStorageRO Bd ≤ (q * Fintype.card B * Fintype.card St : ℝ) / (Fintype.card B : ℝ) ^ k +
        (Fintype.card St : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card B := by
  classical
  unfold advStorageRO
  rw [prob_eq_avg_ind]
  let E : Bd.Ω × ((Fin (k + 1) → B) → S) × (Fin k → B) → Prop := fun p =>
    p.2.2 ∈ qset Bd p.1 p.2.1
  let W : Bd.Ω × ((Fin (k + 1) → B) → S) × (Fin k → B) → Prop := fun p =>
    p.2.2 ∉ qset Bd p.1 p.2.1 ∧ storageWin Bd p.2.1 p.1 p.2.2
  have hpt : ∀ p, ind (storageWin Bd p.2.1 p.1 p.2.2) ≤ ind (E p) + ind (W p) := by
    intro p
    by_cases h : E p
    · rw [ind_of _ h]; linarith [ind_le_one (storageWin Bd p.2.1 p.1 p.2.2), ind_nonneg (W p)]
    · rw [ind_of_not _ h, zero_add]
      by_cases hw : storageWin Bd p.2.1 p.1 p.2.2
      · rw [ind_of _ hw, ind_of _ ⟨h, hw⟩]
      · rw [ind_of_not _ hw]; exact ind_nonneg _
  refine (avg_mono hpt).trans ?_
  rw [avg_add (fun p => ind (E p)) (fun p => ind (W p))]
  apply add_le_add
  · -- the file is among the queried prefixes
    rw [avg_prod (fun p => ind (E p))]
    refine (avg_mono (fun ω => ?_)).trans (avg_const_le _ (by positivity))
    rw [avg_prod]
    refine (avg_mono (fun H => ?_)).trans (avg_const_le _ (by positivity))
    refine (avg_ind_le_card _ (qset Bd ω H) (fun file h => h)).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := qset_card Bd q hq ω H
    have : ((qset Bd ω H).card : ℝ) ≤ (Fintype.card St * Fintype.card B * q : ℕ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  · rw [avg_prod (fun p => ind (W p))]
    refine (avg_mono (fun ω => ?_)).trans (avg_const_le _ (by positivity))
    rw [avg_prod, avg_comm]
    refine (avg_mono (fun file => ?_)).trans (avg_const_le _ (by positivity))
    simp only [W]
    rw [← avg_updF file (fun H => ind (file ∉ qset Bd ω H ∧ storageWin Bd H ω file))]
    rw [avg_prod]
    exact (avg_mono (fun H => win_bound Bd ω file H)).trans (avg_const_le _ (by positivity))

theorem sol_rss_storage {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (k : ℕ) (iv : S) :
    PrefixFree (fun m : Fin (k + 1) → B => List.ofFn m) ∧
    (∀ (f : S × B → S) (file : Fin k → B) (c : B),
      (rssRespond ((rssStore iv file).eval f) c).eval f = (fixedMD iv (fileMsg file c)).eval f) ∧
    (∀ file : Fin k → B, (rssStore (B := B) iv file).depthLE k) ∧
    (∀ (st : S) (c : B), (rssRespond st c).depthLE 1) ∧
    ∀ (St : Type) [Fintype St] (q : ℕ) (Bd : StorageAdv k B S St),
      (∀ ω st c, (Bd.respond ω st c).depthLE q) →
      advStorageRO Bd ≤ (q * Fintype.card B * Fintype.card St : ℝ) / (Fintype.card B : ℝ) ^ k +
        (Fintype.card St : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m m' h
    exact List.ofFn_injective (h.eq_of_length (by simp))
  · intro f file c
    simp only [fixedMD, fileMsg, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append, chain_append_eval, rssRespond, rssStore, OComp.eval]
  · intro file
    have := chain_depth (List.ofFn file) iv
    rw [List.length_ofFn] at this
    exact this
  · intro st c
    exact ⟨le_refl _, fun _ => trivial⟩
  · intro St _ q Bd hq
    exact sol_rss_main q Bd hq

end Sol
end CityIndiff

open CityIndiff

theorem solution {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (k : ℕ) (iv : S) :
    PrefixFree (fun m : Fin (k + 1) → B => List.ofFn m) ∧
    (∀ (f : S × B → S) (file : Fin k → B) (c : B),
      (rssRespond ((rssStore iv file).eval f) c).eval f = (fixedMD iv (fileMsg file c)).eval f) ∧
    (∀ file : Fin k → B, (rssStore (B := B) iv file).depthLE k) ∧
    (∀ (st : S) (c : B), (rssRespond st c).depthLE 1) ∧
    ∀ (St : Type) [Fintype St] (q : ℕ) (Bd : StorageAdv k B S St),
      (∀ ω st c, (Bd.respond ω st c).depthLE q) →
      advStorageRO Bd ≤ (q * Fintype.card B * Fintype.card St : ℝ) / (Fintype.card B : ℝ) ^ k +
        (Fintype.card St : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card B := by
  apply CityIndiff.Sol.sol_rss_storage <;> assumption
