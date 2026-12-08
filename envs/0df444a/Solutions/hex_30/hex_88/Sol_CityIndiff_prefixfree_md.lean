-- Prove2me | solution 1 for CityIndiff.prefixfree_md
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:08.743351+00:00
-- url     : https://prove2.me/submissions/1d864622-12ca-416d-8dcc-6024a57e5c44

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

variable {X Y M Z : Type}

/-- Inline the construction into the distinguisher. -/
def inlineC (C : M → OComp X Y Z) : Dist X Y M Z → OComp X Y Bool
  | .ret b => .ret b
  | .query (.inl m) k => (C m).bind (fun z => inlineC C (k (.inl z)))
  | .query (.inr x) k => .query x (fun y => inlineC C (k (.inr y)))

theorem inlineC_eval (C : M → OComp X Y Z) (D : Dist X Y M Z) (f : X → Y) :
    (inlineC C D).eval f = D.eval (realO C f) := by
  induction D with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m => simp only [inlineC, OC.eval_bind, OComp.eval, realO]; exact ih _
    | inr x => simp only [inlineC, OComp.eval, realO]; exact ih _

theorem inlineC_sim (C : M → OComp X Y Z) (S : Sim X Y M Z) (ω : S.Ω) (D : Dist X Y M Z)
    (s : S.St) : D.sim (hybH C S ω) s = (inlineC C D).sim (S.step ω) s := by
  induction D generalizing s with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [OComp.sim, hybH, inlineC, OC.sim_bind, OComp.map, OC.bind_assoc, OC.bind_ret]
      congr 1; funext p; exact ih _ _
    | inr x =>
      simp only [OComp.sim, hybH, inlineC, OComp.map, OC.bind_assoc, OC.bind_ret]
      congr 1; funext p; exact ih _ _

variable [DecidableEq X]

omit [DecidableEq X] in
theorem prob_eq_avg_bool {Ω : Type} [Fintype Ω] (E : Ω → Bool) :
    prob (fun ω => E ω = true) = avg (fun ω => (fun b : Bool => if b = true then (1:ℝ) else 0) (E ω)) :=
  prob_eq_avg _

theorem ov_nil (g : X → Y) : ov ([] : List (X × Y)) g = g := rfl

theorem hyb_generic [Fintype X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]
    [Nonempty Z] {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp)
    (gz : Z → Y → Y) (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    (C : M → OComp X Y Z) (D : Dist X Y M Z) :
    prob (fun f : X → Y => realOut C D f = true) =
      prob (fun p : (M → Z) × (X → Y) =>
        (((inlineC C D).sim (lazyStep Comp gz p.2) []).eval p.1).1 = true) := by
  rw [prob_eq_avg_bool, prob_eq_avg_bool]
  have := lazy_main hC gz hgz (fun b : Bool => if b = true then (1:ℝ) else 0) (inlineC C D) []
  simp only [ov_nil, inlineC_eval] at this
  exact this

end Sol
end CityIndiff


namespace CityIndiff
namespace Sol

theorem avg_pair_snd {Z T : Type} [Fintype Z] [Fintype T] [Nonempty Z] (ψ : Z × T → ℝ) :
    avg (fun p : Z × (Z × T) => ψ (p.1, p.2.2)) = avg ψ := by
  rw [avg_prod (fun p : Z × (Z × T) => ψ (p.1, p.2.2)), avg_prod ψ]
  congr 1; funext z
  rw [avg_prod (fun y : Z × T => ψ (z, y.2))]
  simp only
  rw [avg_comm (fun (_ : Z) (t : T) => ψ (z, t))]
  congr 1; funext t
  exact avg_const (X := Z) (ψ (z, t))

theorem avg_pair_fst {Z : Type} [Fintype Z] [Nonempty Z] (ψ : Z → ℝ) :
    avg (fun p : Z × Z => ψ p.1) = avg ψ := by
  rw [avg_prod (fun p : Z × Z => ψ p.1)]
  congr 1; funext z
  exact avg_const (X := Z) (ψ z)

section MD
variable {S B M : Type} [DecidableEq S] [DecidableEq B]

theorem mdWalk_mono (L : List ((S × B) × S)) (e : (S × B) × S) (bs : List B) (s t : S)
    (h : mdWalk L bs s = some t) : mdWalk (L ++ [e]) bs s = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    simp only [mdWalk] at h ⊢
    rcases hL : logFind L (s, x) with _ | s'
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [logFind_append_some hL]
      exact ih _ h

theorem md_compOK (iv : S) (pad : M → List B) :
    CompOK (fun (log : List ((S × B) × S)) m q => MDCompletes log iv pad m q) where
  mono := fun L m q e h _ => ⟨mdWalk_mono L e _ _ _ h.1, h.2⟩
  func := fun L m q q' h h' => by
    have h1 := h.1.symm.trans h'.1
    have h2 := h.2.symm.trans h'.2
    exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)

end MD

section Sponge
variable {A Cp M : Type} [AddCommGroup A] [Zero Cp] [DecidableEq A] [DecidableEq Cp]

omit [Zero Cp] in
theorem spongeWalk_mono (L : List ((A × Cp) × (A × Cp))) (e : (A × Cp) × (A × Cp)) (bs : List A)
    (s t : A × Cp) (h : spongeWalk L bs s = some t) : spongeWalk (L ++ [e]) bs s = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    simp only [spongeWalk] at h ⊢
    rcases hL : logFind L (s.1 + x, s.2) with _ | s'
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [logFind_append_some hL]
      exact ih _ h

theorem sponge_compOK (pad : M → List A) :
    CompOK (fun (log : List ((A × Cp) × (A × Cp))) m q => SpongeCompletes log pad m q) where
  mono := fun L m q e h _ => by
    obtain ⟨s', hw, x, hx, hq⟩ := h
    exact ⟨s', spongeWalk_mono L e _ _ _ hw, x, hx, hq⟩
  func := fun L m q q' h h' => by
    obtain ⟨s', hw, x, hx, hq⟩ := h
    obtain ⟨s'', hw', x', hx', hq'⟩ := h'
    have e1 : s' = s'' := Option.some.inj (hw.symm.trans hw')
    have e2 : x = x' := Option.some.inj (hx.symm.trans hx')
    subst e1 e2
    exact hq.symm.trans hq'

end Sponge

theorem chopSim_step {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] (iv : Z × T) (pad : M → List B)
    (ρ : (Z × T) × B → Z × T) :
    (chopSim iv pad).step ρ = lazyStep (fun log m q => MDCompletes log iv pad m q)
      (fun (z : Z) (y : Z × T) => (z, y.2)) ρ := by
  funext log q
  simp only [chopSim, lazyStep]
  rcases h : logFind log q with _ | y
  · simp only
  · rfl

theorem spongeSim_step {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] (pad : M → List A) (ρ : A × Cp → A × Cp) :
    (spongeSim (Cp := Cp) pad).step ρ = lazyStep (fun log m q => SpongeCompletes log pad m q)
      (fun (z : A) (y : A × Cp) => (z, y.2)) ρ := by
  funext log q
  simp only [spongeSim, lazyStep]
  rcases h : logFind log q with _ | y
  · simp only
  · rfl

theorem sol_md_hybrid {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (D : Dist (S × B) S M S) :
    prob (fun f : S × B → S => realOut (mdC iv pad) D f = true) =
      prob (fun p : (M → S) × (mdSim iv pad).Ω =>
        hybOut (mdC iv pad) (mdSim iv pad) D p.1 p.2 = true) := by
  have : Nonempty S := ⟨iv⟩
  have h := hyb_generic (md_compOK iv pad) (fun z _ => z) (avg_pair_fst) (mdC iv pad) D
  rw [h]
  simp only [hybOut, inlineC_sim]
  rfl

theorem sol_chop_hybrid {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (D : Dist ((Z × T) × B) (Z × T) M Z) :
    prob (fun f : (Z × T) × B → Z × T => realOut (chopC iv pad) D f = true) =
      prob (fun p : (M → Z) × (chopSim iv pad).Ω =>
        hybOut (chopC iv pad) (chopSim iv pad) D p.1 p.2 = true) := by
  have : Nonempty Z := ⟨iv.1⟩
  have h := hyb_generic (md_compOK iv pad) (fun z y => (z, y.2)) (avg_pair_snd) (chopC iv pad) D
  rw [h]
  congr 1; funext p
  simp only [hybOut, inlineC_sim]
  rw [chopSim_step]
  rfl

theorem sol_sponge_hybrid {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] [Fintype M] [DecidableEq M]
    (pad : M → List A) (D : Dist (A × Cp) (A × Cp) M A) :
    prob (fun f : A × Cp → A × Cp => realOut (sponge pad) D f = true) =
      prob (fun p : (M → A) × (spongeSim (Cp := Cp) pad).Ω =>
        hybOut (sponge pad) (spongeSim pad) D p.1 p.2 = true) := by
  have h := hyb_generic (sponge_compOK (Cp := Cp) pad) (fun z y => (z, y.2)) (avg_pair_snd)
    (sponge pad) D
  rw [h]
  congr 1; funext p
  simp only [hybOut, inlineC_sim]
  rw [spongeSim_step]
  rfl

end Sol
end CityIndiff


namespace CityIndiff
namespace Sol

theorem lazyStep_depth {X Y M Z : Type} [DecidableEq X] (Comp : List (X × Y) → M → X → Prop)
    (gz : Z → Y → Y) (ρ : X → Y) (log : List (X × Y)) (q : X) :
    (lazyStep Comp gz ρ log q).depthLE 1 := by
  classical
  unfold lazyStep
  rcases logFind log q with _ | y
  · simp only
    split_ifs
    · exact ⟨le_refl _, fun _ => trivial⟩
    · trivial
  · trivial

theorem mdSim_depth {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (iv : S) (pad : M → List B) :
    ∀ ρ log q, ((mdSim iv pad).step ρ log q).depthLE 1 :=
  fun ρ log q => lazyStep_depth (fun log m q => MDCompletes log iv pad m q) (fun z _ => z) ρ log q

theorem chopSim_depth {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] (iv : Z × T) (pad : M → List B) :
    ∀ ρ log q, ((chopSim iv pad).step ρ log q).depthLE 1 := by
  intro ρ log q
  have h := chopSim_step iv pad ρ
  have := lazyStep_depth (fun log m q => MDCompletes log iv pad m q)
    (fun (z : Z) (y : Z × T) => (z, y.2)) ρ log q
  rw [← h] at this
  exact this

theorem spongeSim_depth {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] (pad : M → List A) :
    ∀ ρ log s, ((spongeSim (Cp := Cp) pad).step ρ log s).depthLE 1 := by
  intro ρ log s
  have h := spongeSim_step (Cp := Cp) pad ρ
  have := lazyStep_depth (fun log m q => SpongeCompletes log pad m q)
    (fun (z : A) (y : A × Cp) => (z, y.2)) ρ log s
  rw [← h] at this
  exact this

end Sol
end CityIndiff


namespace CityIndiff
namespace Sol

theorem sol_until_bad {Ω : Type} [Fintype Ω] (E₁ E₂ Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (E₁ ω ↔ E₂ ω)) :
    |prob E₁ - prob E₂| ≤ prob Bad := by
  classical
  unfold prob
  rw [← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have key : ∀ (A B : Ω → Prop), (∀ ω, ¬ Bad ω → (A ω → B ω)) →
      ((Finset.univ.filter A).card : ℝ) ≤ (Finset.univ.filter B).card +
        (Finset.univ.filter Bad).card := by
    intro A B hAB
    have : Finset.univ.filter A ⊆ Finset.univ.filter B ∪ Finset.univ.filter Bad := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl (hAB ω hb hω)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  rw [abs_sub_le_iff]
  constructor
  · have := key E₁ E₂ (fun ω hb => (h ω hb).1); linarith
  · have := key E₂ E₁ (fun ω hb => (h ω hb).2); linarith

open OComp in
theorem depthLE_sim {Q R α Q' R' St : Type} (h : St → Q → OComp Q' R' (R × St)) (k : ℕ)
    (hh : ∀ s q, (h s q).depthLE k) (P : OComp Q R α) (n : ℕ) (hP : P.depthLE n) (s : St) :
    (P.sim h s).depthLE (n * k) := by
  induction P generalizing n s with
  | ret a => trivial
  | query q k' ih =>
    obtain ⟨h1, h2⟩ := hP
    simp only [OComp.sim]
    have hb := OC.costLE_bind (fun _ => 1) (h s q) (fun rs => (k' rs.1).sim h rs.2)
      (n := k) (m := (n - 1) * k) (hh s q) (fun rs => ih rs.1 (n - 1) (h2 rs.1) rs.2)
    have : k + (n - 1) * k = n * k := by
      have h1' : 1 ≤ n := h1
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [Nat.add_mul, Nat.add_comm]
    rw [this] at hb
    exact hb

theorem sol_simAdv_queries {X Y M Z GQ GR : Type} (S : Sim X Y M Z)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (qS qa : ℕ)
    (hS : ∀ ω st x, (S.step ω st x).depthLE qS)
    (hA : ∀ ω st g, (A.step ω st g).depthLE qa) :
    ∀ ω st g, ((simAdv S A).step ω st g).depthLE (qa * max qS 1) := by
  intro ω st g
  apply OC.costLE_map
  apply depthLE_sim
  · intro s q
    cases q with
    | inl m =>
      show (OComp.query m (fun z => OComp.ret (Sum.inl z, s))).costLE _ _
      exact ⟨le_max_right _ _, fun _ => trivial⟩
    | inr x =>
      exact OC.costLE_mono _ _ (OC.costLE_map _ _ _ (hS _ _ _)) (le_max_left _ _)
  · exact hA _ _ _

end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

/-! ## Generic chain constructions: walks, completion, static log facts -/

section Lists
variable {α : Type}

theorem snoc_decomp {L L1 L2 : List α} {a e : α} (h : L ++ [a] = L1 ++ e :: L2) :
    (L2 = [] ∧ L1 = L ∧ e = a) ∨ ∃ L2', L2 = L2' ++ [a] ∧ L = L1 ++ e :: L2' := by
  rcases List.eq_nil_or_concat L2 with h2 | ⟨L2', c, h2⟩
  · subst h2
    have := List.append_inj' (s₁ := L) (t₁ := [a]) (s₂ := L1) (t₂ := [e]) h rfl
    exact Or.inl ⟨rfl, this.1.symm, by simpa using this.2.symm⟩
  · subst h2
    have h' : L ++ [a] = (L1 ++ e :: L2') ++ [c] := by simpa using h
    have := List.append_inj' h' rfl
    right
    refine ⟨L2', ?_, this.1⟩
    simp only [List.concat_eq_append]
    have hc : a = c := by simpa using this.2
    rw [hc]

end Lists

section Log
variable {X Y : Type} [DecidableEq X]

/-- `L` is a sub-map of `L'`. -/
def Sub (L L' : List (X × Y)) : Prop := ∀ x y, logFind L x = some y → logFind L' x = some y

theorem sub_refl (L : List (X × Y)) : Sub L L := fun _ _ h => h

theorem sub_trans {L1 L2 L3 : List (X × Y)} (h1 : Sub L1 L2) (h2 : Sub L2 L3) : Sub L1 L3 :=
  fun x y h => h2 x y (h1 x y h)

theorem sub_append (L R : List (X × Y)) : Sub L (L ++ R) := fun _ _ h => logFind_append_some h R

theorem logFind_decomp {L : List (X × Y)} {x : X} {y : Y} (h : logFind L x = some y) :
    ∃ L1 L2, L = L1 ++ (x, y) :: L2 ∧ logFind L1 x = none := by
  induction L with
  | nil => simp [logFind] at h
  | cons e es ih =>
    simp only [logFind] at h
    by_cases he : e.1 = x
    · rw [if_pos he] at h
      cases h
      refine ⟨[], es, ?_, rfl⟩
      obtain ⟨a, b⟩ := e
      simp only at he
      subst he; rfl
    · rw [if_neg he] at h
      obtain ⟨L1, L2, h1, h2⟩ := ih h
      refine ⟨e :: L1, L2, by rw [h1]; rfl, ?_⟩
      simp [logFind, he, h2]

theorem logFind_of_decomp {L L1 L2 : List (X × Y)} {x : X} {y : Y}
    (h : L = L1 ++ (x, y) :: L2) (h1 : logFind L1 x = none) : logFind L x = some y := by
  subst h
  rw [logFind_append_none h1]
  simp [logFind]

theorem logFind_mem {L : List (X × Y)} {x : X} {y : Y} (h : logFind L x = some y) :
    (x, y) ∈ L := by
  obtain ⟨L1, L2, h1, -⟩ := logFind_decomp h
  rw [h1]; simp

theorem logFind_two {L : List (X × Y)} {a b : X} {u v : Y} (ha : logFind L a = some u)
    (hb : logFind L b = some v) (hab : a ≠ b) :
    (∃ L1 L2, L = L1 ++ (b, v) :: L2 ∧ (a, u) ∈ L1) ∨
      (∃ L1 L2, L = L1 ++ (a, u) :: L2 ∧ (b, v) ∈ L1) := by
  induction L with
  | nil => simp [logFind] at ha
  | cons e es ih =>
    simp only [logFind] at ha hb
    by_cases hea : e.1 = a
    · rw [if_pos hea] at ha
      have heb : ¬ e.1 = b := fun h => hab (hea.symm.trans h)
      rw [if_neg heb] at hb
      obtain ⟨L1, L2, h1, -⟩ := logFind_decomp hb
      left
      refine ⟨e :: L1, L2, by rw [h1]; rfl, ?_⟩
      cases ha
      obtain ⟨e1, e2⟩ := e
      simp only at hea; subst hea; simp
    · rw [if_neg hea] at ha
      by_cases heb : e.1 = b
      · rw [if_pos heb] at hb
        obtain ⟨L1, L2, h1, -⟩ := logFind_decomp ha
        right
        refine ⟨e :: L1, L2, by rw [h1]; rfl, ?_⟩
        cases hb
        obtain ⟨e1, e2⟩ := e
        simp only at heb; subst heb; simp
      · rw [if_neg heb] at hb
        rcases ih ha hb with ⟨L1, L2, h1, h2⟩ | ⟨L1, L2, h1, h2⟩
        · left; exact ⟨e :: L1, L2, by rw [h1]; rfl, List.mem_cons_of_mem _ h2⟩
        · right; exact ⟨e :: L1, L2, by rw [h1]; rfl, List.mem_cons_of_mem _ h2⟩

end Log

section Walk
variable {X Y B : Type} [DecidableEq X] (ext : Y → B → X)

/-- Follow a block list from a node through the log. -/
def walk (L : List (X × Y)) : List B → Y → Option Y
  | [], y => some y
  | b :: bs, y => (logFind L (ext y b)).bind (walk L bs)

theorem walk_append (L : List (X × Y)) (l1 l2 : List B) (y : Y) :
    walk ext L (l1 ++ l2) y = (walk ext L l1 y).bind (walk ext L l2) := by
  induction l1 generalizing y with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, walk]
    rcases logFind L (ext y b) with _ | w
    · rfl
    · simp [ih]

theorem walk_snoc (L : List (X × Y)) (bs : List B) (b : B) (y : Y) :
    walk ext L (bs ++ [b]) y = (walk ext L bs y).bind (fun w => logFind L (ext w b)) := by
  rw [walk_append]
  rcases walk ext L bs y with _ | w
  · rfl
  · simp only [Option.bind_some, walk]
    rcases logFind L (ext w b) with _ | v <;> rfl

theorem walk_snoc_some {L : List (X × Y)} {bs : List B} {b : B} {y u : Y}
    (h : walk ext L (bs ++ [b]) y = some u) :
    ∃ w, walk ext L bs y = some w ∧ logFind L (ext w b) = some u := by
  rw [walk_snoc] at h
  rcases hw : walk ext L bs y with _ | w
  · rw [hw] at h; cases h
  · rw [hw] at h; exact ⟨w, rfl, h⟩

theorem walk_mono {L L' : List (X × Y)} (hs : Sub L L') {bs : List B} {y u : Y}
    (h : walk ext L bs y = some u) : walk ext L' bs y = some u := by
  induction bs generalizing y with
  | nil => exact h
  | cons b bs ih =>
    simp only [walk] at h ⊢
    rcases hL : logFind L (ext y b) with _ | w
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [hs _ _ hL]
      exact ih h

theorem walk_prefix_some {L : List (X × Y)} {l1 l2 : List B} {y u : Y}
    (h : walk ext L (l1 ++ l2) y = some u) : ∃ w, walk ext L l1 y = some w := by
  rw [walk_append] at h
  rcases hw : walk ext L l1 y with _ | w
  · rw [hw] at h; cases h
  · exact ⟨w, rfl⟩

end Walk

section Static
variable {X Y B M K : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)

/-- The query `x` completes message `m` in log `L`. -/
def Comp (L : List (X × Y)) (m : M) (x : X) : Prop :=
  ∃ u, walk ext L (pad m).dropLast y0 = some u ∧ ∃ b, (pad m).getLast? = some b ∧ ext u b = x

theorem comp_mono {L L' : List (X × Y)} (hs : Sub L L') {m : M} {x : X}
    (h : Comp ext y0 pad L m x) : Comp ext y0 pad L' m x := by
  obtain ⟨u, hu, b, hb, hx⟩ := h
  exact ⟨u, walk_mono ext hs hu, b, hb, hx⟩

variable (κ : Y → K) (π : X → K)
set_option linter.unusedSectionVars false

/-- The new answer `y` is fresh with respect to the log `L`: its key differs from the key of
the root, of every logged answer and of every logged query. -/
def Fresh (L : List (X × Y)) (y : Y) : Prop :=
  κ y ≠ κ y0 ∧ ∀ e ∈ L, κ y ≠ κ e.2 ∧ κ y ≠ π e.1

/-- Every answer in the log is fresh with respect to its prefix. -/
def Good (L : List (X × Y)) : Prop :=
  ∀ L1 e L2, L = L1 ++ e :: L2 → Fresh y0 κ π L1 e.2

theorem good_nil : Good y0 κ π ([] : List (X × Y)) := by
  intro L1 e L2 h
  cases L1 <;> simp at h

theorem good_snoc {L : List (X × Y)} {e : X × Y} :
    Good y0 κ π (L ++ [e]) ↔ Good y0 κ π L ∧ Fresh y0 κ π L e.2 := by
  constructor
  · intro h
    refine ⟨fun L1 e' L2 h' => h L1 e' (L2 ++ [e]) (by rw [h']; simp), h L e [] (by simp)⟩
  · rintro ⟨h1, h2⟩ L1 e' L2 h'
    rcases snoc_decomp h' with ⟨-, hL1, he⟩ | ⟨L2', -, hL⟩
    · rw [hL1, he]; exact h2
    · exact h1 L1 e' L2' hL

variable {ext y0 κ π}

/-- Path uniqueness: two walks from the root reaching nodes with equal keys follow the same
block list. -/
theorem p3 (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    {E : List (X × Y)} (hG : Good y0 κ π E) :
    ∀ n (bs1 bs2 : List B) (u1 u2 : Y), bs1.length + bs2.length ≤ n →
      walk ext E bs1 y0 = some u1 → walk ext E bs2 y0 = some u2 → κ u1 = κ u2 → bs1 = bs2 := by
  intro n
  induction n with
  | zero =>
    intro bs1 bs2 u1 u2 hn _ _ _
    have h1 : bs1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : bs2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, h2]
  | succ n ih =>
    intro bs1 bs2 u1 u2 hn hw1 hw2 hk
    -- a non-root walk ends at a fresh answer
    have nonroot : ∀ (bs : List B) (b : B) (u : Y), walk ext E (bs ++ [b]) y0 = some u →
        κ u ≠ κ y0 := by
      intro bs b u hw
      obtain ⟨w, -, hx⟩ := walk_snoc_some ext hw
      obtain ⟨L1, L2, hE, -⟩ := logFind_decomp hx
      exact (hG L1 _ L2 hE).1
    rcases List.eq_nil_or_concat bs1 with h1 | ⟨bs1', b1, h1⟩ <;>
      rcases List.eq_nil_or_concat bs2 with h2 | ⟨bs2', b2, h2⟩
    · rw [h1, h2]
    · subst h1 h2
      simp only [List.concat_eq_append] at hw2
      simp only [walk] at hw1; cases hw1
      exact absurd hk.symm (nonroot _ _ _ hw2)
    · subst h1 h2
      simp only [List.concat_eq_append] at hw1
      simp only [walk] at hw2; cases hw2
      exact absurd hk (nonroot _ _ _ hw1)
    · subst h1 h2
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw1 hw2 hn ⊢
      obtain ⟨w1, hw1', hx1⟩ := walk_snoc_some ext hw1
      obtain ⟨w2, hw2', hx2⟩ := walk_snoc_some ext hw2
      by_cases hx : ext w1 b1 = ext w2 b2
      · have hkw : κ w1 = κ w2 := by rw [← hπ w1 b1, ← hπ w2 b2, hx]
        have hbs := ih bs1' bs2' w1 w2 (by omega) hw1' hw2' hkw
        subst hbs
        rw [hw1'] at hw2'
        cases hw2'
        rw [hinj _ _ _ hx]
      · exfalso
        rcases logFind_two hx1 hx2 hx with ⟨L1, L2, hE, hm⟩ | ⟨L1, L2, hE, hm⟩
        · exact ((hG L1 _ L2 hE).2 _ hm).1 hk.symm
        · exact ((hG L1 _ L2 hE).2 _ hm).1 hk

/-- Order: the walk to the predecessor of a logged query lies before it in the log. -/
theorem p1 (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    {E : List (X × Y)} (hG : Good y0 κ π E) (bs : List B) :
    ∀ (L1 L2 : List (X × Y)) (x : X) (y u : Y) (b : B), E = L1 ++ (x, y) :: L2 →
      logFind L1 x = none → walk ext E bs y0 = some u → ext u b = x → walk ext L1 bs y0 = some u := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro L1 L2 x y u b _ _ hw _
    simpa [walk] using hw
  | append_singleton bs' b' ih =>
    intro L1 L2 x y u b hE hL1 hw hx
    obtain ⟨w, hw', hx'⟩ := walk_snoc_some ext hw
    have hxE : logFind E x = some y := logFind_of_decomp hE hL1
    have key : logFind L1 (ext w b') = some u := by
      rcases h1 : logFind L1 (ext w b') with _ | u''
      · exfalso
        by_cases hxx : ext w b' = x
        · rw [hxx, hxE] at hx'
          cases hx'
          have hk : κ w = κ y := by rw [← hπ w b', hxx, ← hx, hπ]
          have := p3 hπ hinj hG _ bs' (bs' ++ [b']) w y le_rfl hw' hw hk
          have := congrArg List.length this
          simp at this
        · have h2 : logFind L2 (ext w b') = some u := by
            rw [hE, logFind_append_none h1] at hx'
            simpa [logFind, Ne.symm hxx] using hx'
          obtain ⟨L3, L4, hL2, -⟩ := logFind_decomp h2
          have hE' : E = (L1 ++ (x, y) :: L3) ++ (ext w b', u) :: L4 := by
            rw [hE, hL2]; simp
          have := ((hG _ _ L4 hE').2 (x, y) (by simp)).2
          apply this
          simp only
          rw [← hx, hπ]
      · have : logFind E (ext w b') = some u'' := by
          rw [hE]; exact logFind_append_some h1 _
        rw [hx'] at this
        cases this
        rfl
    obtain ⟨L1a, L1b, hL1', hL1a⟩ := logFind_decomp key
    have hE' : E = L1a ++ (ext w b', u) :: (L1b ++ (x, y) :: L2) := by rw [hE, hL1']; simp
    have := ih L1a _ (ext w b') u w b' hE' hL1a hw' rfl
    have hsub : Sub L1a L1 := by rw [hL1']; exact sub_append _ _
    rw [walk_snoc, walk_mono ext hsub this]
    simpa using key

theorem comp_unique (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) {E : List (X × Y)} (hG : Good y0 κ π E) {m m' : M} {x : X}
    (h : Comp ext y0 pad E m x) (h' : Comp ext y0 pad E m' x) : m = m' := by
  obtain ⟨u, hu, b, hb, hx⟩ := h
  obtain ⟨u', hu', b', hb', hx'⟩ := h'
  have hk : κ u = κ u' := by rw [← hπ u b, ← hπ u' b', hx, hx']
  have hd := p3 hπ hinj hG _ _ _ u u' le_rfl hu hu' hk
  rw [hd, hu'] at hu
  cases hu
  have hbb := hinj _ _ _ (hx.trans hx'.symm)
  subst hbb
  apply hpinj
  rw [← List.dropLast_append_getLast? b hb, ← List.dropLast_append_getLast? b hb', hd]

end Static

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

section Runs
variable {X Y B M Z : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)
  (gz : Z → Y → Y)

/-- The simulator's answer to a fresh query `x` in log `L`. -/
noncomputable def dec (F : M → Z) (ρ : X → Y) (L : List (X × Y)) (x : X) : Y := by
  classical
  exact if h : ∃ m, Comp ext y0 pad L m x then gz (F (Classical.choose h)) (ρ x) else ρ x

/-- One simulator step, evaluated against `F`. -/
noncomputable def stepE (F : M → Z) (ρ : X → Y) (L : List (X × Y)) (x : X) : Y × List (X × Y) :=
  (lazyStep (Comp ext y0 pad) gz ρ L x).eval F

theorem stepE_eq (F : M → Z) (ρ : X → Y) (L : List (X × Y)) (x : X) :
    stepE ext y0 pad gz F ρ L x = match logFind L x with
      | some y => (y, L)
      | none => (dec ext y0 pad gz F ρ L x, L ++ [(x, dec ext y0 pad gz F ρ L x)]) := by
  unfold stepE lazyStep dec
  rcases h : logFind L x with _ | y
  · simp only
    split_ifs <;> rfl
  · rfl

theorem stepE_some {F : M → Z} {ρ : X → Y} {L : List (X × Y)} {x : X} {y : Y}
    (h : logFind L x = some y) : stepE ext y0 pad gz F ρ L x = (y, L) := by
  rw [stepE_eq, h]

theorem stepE_none {F : M → Z} {ρ : X → Y} {L : List (X × Y)} {x : X}
    (h : logFind L x = none) : stepE ext y0 pad gz F ρ L x =
      (dec ext y0 pad gz F ρ L x, L ++ [(x, dec ext y0 pad gz F ρ L x)]) := by
  rw [stepE_eq, h]

theorem stepE_find (F : M → Z) (ρ : X → Y) (L : List (X × Y)) (x : X) :
    logFind (stepE ext y0 pad gz F ρ L x).2 x = some (stepE ext y0 pad gz F ρ L x).1 := by
  rcases h : logFind L x with _ | y
  · rw [stepE_none ext y0 pad gz h, logFind_append_none h]; simp [logFind]
  · rw [stepE_some ext y0 pad gz h]; exact h

theorem stepE_prefix (F : M → Z) (ρ : X → Y) (L : List (X × Y)) (x : X) :
    ∃ R, (stepE ext y0 pad gz F ρ L x).2 = L ++ R := by
  rcases h : logFind L x with _ | y
  · rw [stepE_none ext y0 pad gz h]; exact ⟨_, rfl⟩
  · rw [stepE_some ext y0 pad gz h]; exact ⟨[], by simp⟩

/-- Hybrid-style run of a primitive program through the simulator. -/
noncomputable def runH (F : M → Z) (ρ : X → Y) {α : Type} (P : OComp X Y α)
    (L : List (X × Y)) : α × List (X × Y) :=
  (P.sim (lazyStep (Comp ext y0 pad) gz ρ) L).eval F

theorem runH_ret (F : M → Z) (ρ : X → Y) {α : Type} (a : α) (L : List (X × Y)) :
    runH ext y0 pad gz F ρ (OComp.ret a) L = (a, L) := rfl

theorem runH_query (F : M → Z) (ρ : X → Y) {α : Type} (x : X) (k : Y → OComp X Y α)
    (L : List (X × Y)) :
    runH ext y0 pad gz F ρ (OComp.query x k) L =
      runH ext y0 pad gz F ρ (k (stepE ext y0 pad gz F ρ L x).1)
        (stepE ext y0 pad gz F ρ L x).2 := by
  unfold runH stepE
  rw [OComp.sim, OC.eval_bind]

theorem runH_bind (F : M → Z) (ρ : X → Y) {α β : Type} (P : OComp X Y α)
    (g : α → OComp X Y β) (L : List (X × Y)) :
    runH ext y0 pad gz F ρ (P.bind g) L =
      runH ext y0 pad gz F ρ (g (runH ext y0 pad gz F ρ P L).1) (runH ext y0 pad gz F ρ P L).2 := by
  unfold runH
  rw [OC.sim_bind, OC.eval_bind]

theorem runH_map (F : M → Z) (ρ : X → Y) {α β : Type} (P : OComp X Y α)
    (g : α → β) (L : List (X × Y)) :
    runH ext y0 pad gz F ρ (P.map g) L =
      (g (runH ext y0 pad gz F ρ P L).1, (runH ext y0 pad gz F ρ P L).2) := by
  unfold OComp.map
  rw [runH_bind]; rfl

theorem runH_prefix (F : M → Z) (ρ : X → Y) {α : Type} (P : OComp X Y α) (L : List (X × Y)) :
    ∃ R, (runH ext y0 pad gz F ρ P L).2 = L ++ R := by
  induction P generalizing L with
  | ret a => exact ⟨[], by simp [runH_ret]⟩
  | query x k ih =>
    rw [runH_query]
    obtain ⟨R1, h1⟩ := stepE_prefix ext y0 pad gz F ρ L x
    obtain ⟨R2, h2⟩ := ih (stepE ext y0 pad gz F ρ L x).1 (stepE ext y0 pad gz F ρ L x).2
    exact ⟨R1 ++ R2, by rw [h2, h1]; simp⟩

/-- The ideal-world handler with the generic simulator. -/
noncomputable def idealH (ρ : X → Y) :
    List (X × Y) → M ⊕ X → OComp M Z ((Z ⊕ Y) × List (X × Y))
  | L, .inl m => .query m (fun z => .ret (.inl z, L))
  | L, .inr x => (lazyStep (Comp ext y0 pad) gz ρ L x).map (fun p => (.inr p.1, p.2))

/-- Ideal-world run of a distinguisher. -/
noncomputable def runI (F : M → Z) (ρ : X → Y) {α : Type} (D : OComp (M ⊕ X) (Z ⊕ Y) α)
    (L : List (X × Y)) : α × List (X × Y) :=
  (D.sim (idealH ext y0 pad gz ρ) L).eval F

theorem runI_ret (F : M → Z) (ρ : X → Y) {α : Type} (a : α) (L : List (X × Y)) :
    runI ext y0 pad gz F ρ (OComp.ret a) L = (a, L) := rfl

theorem runI_inl (F : M → Z) (ρ : X → Y) {α : Type} (m : M)
    (k : Z ⊕ Y → OComp (M ⊕ X) (Z ⊕ Y) α) (L : List (X × Y)) :
    runI ext y0 pad gz F ρ (OComp.query (.inl m) k) L = runI ext y0 pad gz F ρ (k (.inl (F m))) L := by
  unfold runI
  rw [OComp.sim, OC.eval_bind]; rfl

theorem runI_inr (F : M → Z) (ρ : X → Y) {α : Type} (x : X)
    (k : Z ⊕ Y → OComp (M ⊕ X) (Z ⊕ Y) α) (L : List (X × Y)) :
    runI ext y0 pad gz F ρ (OComp.query (.inr x) k) L =
      runI ext y0 pad gz F ρ (k (.inr (stepE ext y0 pad gz F ρ L x).1))
        (stepE ext y0 pad gz F ρ L x).2 := by
  unfold runI stepE
  rw [OComp.sim, OC.eval_bind]
  simp only [idealH, OComp.map, OC.eval_bind]
  rfl

theorem runI_prefix (F : M → Z) (ρ : X → Y) {α : Type} (D : OComp (M ⊕ X) (Z ⊕ Y) α)
    (L : List (X × Y)) : ∃ R, (runI ext y0 pad gz F ρ D L).2 = L ++ R := by
  induction D generalizing L with
  | ret a => exact ⟨[], by simp [runI_ret]⟩
  | query q k ih =>
    cases q with
    | inl m => rw [runI_inl]; exact ih _ L
    | inr x =>
      rw [runI_inr]
      obtain ⟨R1, h1⟩ := stepE_prefix ext y0 pad gz F ρ L x
      obtain ⟨R2, h2⟩ := ih (.inr (stepE ext y0 pad gz F ρ L x).1) (stepE ext y0 pad gz F ρ L x).2
      exact ⟨R1 ++ R2, by rw [h2, h1]; simp⟩

/-! ### The simulator-log invariant -/

/-- Every entry of the log is a fresh simulator answer computed on its prefix. -/
def SL (F : M → Z) (ρ : X → Y) (L : List (X × Y)) : Prop :=
  ∀ L1 x y L2, L = L1 ++ (x, y) :: L2 → logFind L1 x = none ∧ y = dec ext y0 pad gz F ρ L1 x

theorem SL_nil (F : M → Z) (ρ : X → Y) : SL ext y0 pad gz F ρ [] := by
  intro L1 x y L2 h
  cases L1 <;> simp at h

theorem SL_step {F : M → Z} {ρ : X → Y} {L : List (X × Y)} (h : SL ext y0 pad gz F ρ L) (x : X) :
    SL ext y0 pad gz F ρ (stepE ext y0 pad gz F ρ L x).2 := by
  rcases hx : logFind L x with _ | y
  · rw [stepE_none ext y0 pad gz hx]
    intro L1 x' y' L2 h'
    rcases snoc_decomp h' with ⟨-, hL1, he⟩ | ⟨L2', -, hL⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      subst hL1
      exact ⟨hx, rfl⟩
    · exact h L1 x' y' L2' hL
  · rw [stepE_some ext y0 pad gz hx]; exact h

theorem SL_runH {F : M → Z} {ρ : X → Y} {α : Type} (P : OComp X Y α) :
    ∀ {L : List (X × Y)}, SL ext y0 pad gz F ρ L → SL ext y0 pad gz F ρ (runH ext y0 pad gz F ρ P L).2 := by
  induction P with
  | ret a => intro L h; exact h
  | query x k ih => intro L h; rw [runH_query]; exact ih _ (SL_step ext y0 pad gz h x)

theorem SL_runI {F : M → Z} {ρ : X → Y} {α : Type} (D : OComp (M ⊕ X) (Z ⊕ Y) α) :
    ∀ {L : List (X × Y)}, SL ext y0 pad gz F ρ L → SL ext y0 pad gz F ρ (runI ext y0 pad gz F ρ D L).2 := by
  induction D with
  | ret a => intro L h; exact h
  | query q k ih =>
    intro L h
    cases q with
    | inl m => rw [runI_inl]; exact ih _ h
    | inr x => rw [runI_inr]; exact ih _ (SL_step ext y0 pad gz h x)

end Runs

/-! ### The distinguisher with a final phase recomputing all construction queries -/

section DStar
variable {X Y B M Z : Type} (ext : Y → B → X) (y0 : Y) (pad : M → List B)

/-- Iterate the primitive along a block list. -/
def chainG : List B → Y → OComp X Y Y
  | [], y => .ret y
  | b :: bs, y => .query (ext y b) (fun y' => chainG bs y')

/-- Run a primitive program as primitive queries of a distinguisher. -/
def liftP {α : Type} : OComp X Y α → OComp (M ⊕ X) (Z ⊕ Y) α
  | .ret a => .ret a
  | .query x k => .query (.inr x) (fun r => liftP (k (Sum.elim (fun _ => y0) id r)))

/-- Recompute the chains of the listed messages, then output `b`. -/
def endPhase : List M → Bool → OComp (M ⊕ X) (Z ⊕ Y) Bool
  | [], b => .ret b
  | m :: ms, b => (liftP (M := M) (Z := Z) y0 (chainG ext (pad m) y0)).bind (fun _ => endPhase ms b)

/-- `D*`: run `D`, remembering its construction queries; at the end recompute their chains by
primitive queries. -/
def dstar : OComp (M ⊕ X) (Z ⊕ Y) Bool → List M → OComp (M ⊕ X) (Z ⊕ Y) Bool
  | .ret b, pend => endPhase ext y0 pad pend b
  | .query (.inl m) k, pend => .query (.inl m) (fun r => dstar (k r) (pend ++ [m]))
  | .query (.inr x) k, pend => .query (.inr x) (fun r => dstar (k r) pend)

end DStar

section DStarRun
variable {X Y B M Z : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)
  (gz : Z → Y → Y)

theorem runI_liftP_bind (F : M → Z) (ρ : X → Y) {α β : Type} (P : OComp X Y α)
    (g : α → OComp (M ⊕ X) (Z ⊕ Y) β) (L : List (X × Y)) :
    runI ext y0 pad gz F ρ ((liftP (M := M) (Z := Z) y0 P).bind g) L =
      runI ext y0 pad gz F ρ (g (runH ext y0 pad gz F ρ P L).1) (runH ext y0 pad gz F ρ P L).2 := by
  induction P generalizing L with
  | ret a => rfl
  | query x k ih =>
    rw [runH_query]
    simp only [liftP, OC.bind_query]
    rw [runI_inr]
    exact ih _ _

theorem chain_walk (F : M → Z) (ρ : X → Y) (bs : List B) :
    ∀ (w : Y) (L : List (X × Y)),
      walk ext (runH ext y0 pad gz F ρ (chainG ext bs w) L).2 bs w =
        some (runH ext y0 pad gz F ρ (chainG ext bs w) L).1 := by
  induction bs with
  | nil => intro w L; rfl
  | cons b bs ih =>
    intro w L
    simp only [chainG]
    rw [runH_query]
    set s := stepE ext y0 pad gz F ρ L (ext w b)
    have h1 := ih s.1 s.2
    obtain ⟨R, hR⟩ := runH_prefix ext y0 pad gz F ρ (chainG ext bs s.1) s.2
    have hf : logFind (runH ext y0 pad gz F ρ (chainG ext bs s.1) s.2).2 (ext w b) = some s.1 := by
      rw [hR]; exact logFind_append_some (stepE_find ext y0 pad gz F ρ L (ext w b)) R
    simp only [walk, hf, Option.bind_some]
    exact h1

theorem endPhase_walk (F : M → Z) (ρ : X → Y) (ms : List M) (b : Bool) :
    ∀ (L : List (X × Y)), ∀ m ∈ ms, ∃ u,
      walk ext (runI ext y0 pad gz F ρ (endPhase ext y0 pad ms b) L).2 (pad m) y0 = some u := by
  induction ms with
  | nil => intro L m hm; simp at hm
  | cons m' ms ih =>
    intro L m hm
    simp only [endPhase]
    rw [runI_liftP_bind]
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨R, hR⟩ := runI_prefix ext y0 pad gz F ρ (endPhase ext y0 pad ms b)
        (runH ext y0 pad gz F ρ (chainG ext (pad m) y0) L).2
      refine ⟨(runH ext y0 pad gz F ρ (chainG ext (pad m) y0) L).1, ?_⟩
      rw [hR]
      exact walk_mono ext (sub_append _ _) (chain_walk ext y0 pad gz F ρ (pad m) y0 L)
    · exact ih _ m hm

theorem dstar_walk (F : M → Z) (ρ : X → Y) (D : OComp (M ⊕ X) (Z ⊕ Y) Bool) :
    ∀ (pend : List M) (V : List (X × Y)), ∀ m ∈ pend, ∃ u,
      walk ext (runI ext y0 pad gz F ρ (dstar ext y0 pad D pend) V).2 (pad m) y0 = some u := by
  induction D with
  | ret b => intro pend V m hm; exact endPhase_walk ext y0 pad gz F ρ pend b V m hm
  | query q k ih =>
    intro pend V m hm
    cases q with
    | inl m' =>
      simp only [dstar]
      rw [runI_inl]
      exact ih _ _ _ m (List.mem_append_left _ hm)
    | inr x =>
      simp only [dstar]
      rw [runI_inr]
      exact ih _ _ _ m hm

end DStarRun

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

section Couple
variable {X Y B M Z K : Type} [DecidableEq X] {ext : Y → B → X} {y0 : Y} {pad : M → List B}
  {gz : Z → Y → Y} {κ : Y → K} {π : X → K}

variable (ext y0 pad κ) in
/-- Interior block lists: prefixes of a padded message without its last block. -/
def IntS (bs : List B) : Prop := ∃ m, bs <+: (pad m).dropLast

variable (ext y0 pad κ) in
/-- Path uniqueness for interior block lists. -/
def HP3 (E : List (X × Y)) : Prop :=
  ∀ (bs1 bs2 : List B) (u1 u2 : Y), IntS pad bs1 → IntS pad bs2 →
    walk ext E bs1 y0 = some u1 → walk ext E bs2 y0 = some u2 → κ u1 = κ u2 → bs1 = bs2

variable (ext y0 pad κ) in
/-- Order for interior block lists. -/
def HP1 (E : List (X × Y)) : Prop :=
  ∀ bs, IntS pad bs → ∀ (L1 L2 : List (X × Y)) (x : X) (y u : Y) (b : B), E = L1 ++ (x, y) :: L2 →
      logFind L1 x = none → walk ext E bs y0 = some u → ext u b = x → walk ext L1 bs y0 = some u

theorem intS_pre {pre bs : List B} {b : B} {m : M} (h : pre ++ b :: bs = pad m) : IntS pad pre := by
  refine ⟨m, ?_⟩
  rw [← h, List.dropLast_append_of_ne_nil (by simp)]
  exact List.prefix_append _ _

theorem good_HP (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    {E : List (X × Y)} (hG : Good y0 κ π E) : HP3 ext y0 pad κ E ∧ HP1 ext y0 pad E :=
  ⟨fun bs1 bs2 u1 u2 _ _ h1 h2 hk => p3 hπ hinj hG _ bs1 bs2 u1 u2 le_rfl h1 h2 hk,
   fun bs _ L1 L2 x y u b hE hL1 hw hx => p1 hπ hinj hG bs L1 L2 x y u b hE hL1 hw hx⟩

theorem comp_unique' (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) {E : List (X × Y)} (hP : HP3 ext y0 pad κ E) {m m' : M} {x : X}
    (h : Comp ext y0 pad E m x) (h' : Comp ext y0 pad E m' x) : m = m' := by
  obtain ⟨u, hu, b, hb, hx⟩ := h
  obtain ⟨u', hu', b', hb', hx'⟩ := h'
  have hk : κ u = κ u' := by rw [← hπ u b, ← hπ u' b', hx, hx']
  have hd := hP _ _ u u' ⟨m, List.prefix_refl _⟩ ⟨m', List.prefix_refl _⟩ hu hu' hk
  rw [hd, hu'] at hu
  cases hu
  have hbb := hinj _ _ _ (hx.trans hx'.symm)
  subst hbb
  apply hpinj
  rw [← List.dropLast_append_getLast? b hb, ← List.dropLast_append_getLast? b hb', hd]

theorem sub_snoc {L E : List (X × Y)} {x : X} {v : Y} (hs : Sub L E) (hx : logFind E x = some v) :
    Sub (L ++ [(x, v)]) E := by
  intro x' y' h
  rw [logFind_append] at h
  rcases h' : logFind L x' with _ | w
  · rw [h'] at h
    simp only [logFind_single] at h
    split_ifs at h with hxx
    · cases h; subst hxx; exact hx
  · rw [h'] at h; cases h; exact hs _ _ h'

theorem dec_eq (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) {F : M → Z} {ρ : X → Y} {E : List (X × Y)}
    (hG : HP3 ext y0 pad κ E ∧ HP1 ext y0 pad E) (hS : SL ext y0 pad gz F ρ E) {L L1 L2 : List (X × Y)} {x : X} {y : Y}
    (hsub : Sub L E) (hE : E = L1 ++ (x, y) :: L2) (hL1 : logFind L1 x = none)
    (hcl : ∀ m, Comp ext y0 pad E m x → Comp ext y0 pad L m x) :
    dec ext y0 pad gz F ρ L x = y := by
  have hy : y = dec ext y0 pad gz F ρ L1 x := (hS L1 x y L2 hE).2
  have hs1 : Sub L1 E := by rw [hE]; exact sub_append _ _
  have hiff : ∀ m, Comp ext y0 pad L m x ↔ Comp ext y0 pad L1 m x := by
    intro m
    constructor
    · intro h
      obtain ⟨u, hu, b, hb, hx⟩ := comp_mono ext y0 pad hsub h
      exact ⟨u, hG.2 _ ⟨m, List.prefix_refl _⟩ L1 L2 x y u b hE hL1 hu hx, b, hb, hx⟩
    · intro h
      exact hcl m (comp_mono ext y0 pad hs1 h)
  rw [hy]
  unfold dec
  by_cases h : ∃ m, Comp ext y0 pad L m x
  · have h1 : ∃ m, Comp ext y0 pad L1 m x := let ⟨m, hm⟩ := h; ⟨m, (hiff m).1 hm⟩
    rw [dif_pos h, dif_pos h1]
    congr 2
    exact comp_unique' hπ hinj hpinj hG.1 (comp_mono ext y0 pad hsub (Classical.choose_spec h))
      (comp_mono ext y0 pad hs1 (Classical.choose_spec h1))
  · have h1 : ¬ ∃ m, Comp ext y0 pad L1 m x := fun ⟨m, hm⟩ => h ⟨m, (hiff m).2 hm⟩
    rw [dif_neg h, dif_neg h1]

theorem final_out (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) (out : Y → Z)
    (hout : ∀ z y, out (gz z y) = z) {F : M → Z} {ρ : X → Y} {E : List (X × Y)}
    (hG : HP3 ext y0 pad κ E ∧ HP1 ext y0 pad E) (hS : SL ext y0 pad gz F ρ E) {m : M} {u : Y}
    (hw : walk ext E (pad m) y0 = some u) : out u = F m := by
  have hb := List.getLast?_eq_some_getLast (hne m)
  set b := (pad m).getLast (hne m)
  have hsplit := List.dropLast_append_getLast? b hb
  rw [← hsplit] at hw
  obtain ⟨w, hw', hx⟩ := walk_snoc_some ext hw
  obtain ⟨L1, L2, hE, hL1⟩ := logFind_decomp hx
  have hy := (hS L1 _ u L2 hE).2
  have hc : Comp ext y0 pad L1 m (ext w b) :=
    ⟨w, hG.2 _ ⟨m, List.prefix_refl _⟩ L1 L2 _ u w b hE hL1 hw' rfl, b, hb, rfl⟩
  have hs1 : Sub L1 E := by rw [hE]; exact sub_append _ _
  have hex : ∃ m', Comp ext y0 pad L1 m' (ext w b) := ⟨m, hc⟩
  rw [hy]
  unfold dec
  rw [dif_pos hex, hout]
  congr 1
  exact comp_unique' hπ hinj hpinj hG.1 (comp_mono ext y0 pad hs1 (Classical.choose_spec hex))
    (comp_mono ext y0 pad hs1 hc)

theorem hyb_chain (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) {F : M → Z} {ρ : X → Y} {E : List (X × Y)}
    (hG : HP3 ext y0 pad κ E ∧ HP1 ext y0 pad E) (hS : SL ext y0 pad gz F ρ E) (m : M)
    (hwE : ∃ u, walk ext E (pad m) y0 = some u) (bs : List B) :
    ∀ (pre : List B) (w : Y) (Lh : List (X × Y)), pre ++ bs = pad m →
      walk ext E pre y0 = some w → walk ext Lh pre y0 = some w → Sub Lh E →
      walk ext E (pad m) y0 = some (runH ext y0 pad gz F ρ (chainG ext bs w) Lh).1 ∧
        Sub (runH ext y0 pad gz F ρ (chainG ext bs w) Lh).2 E := by
  induction bs with
  | nil =>
    intro pre w Lh hpre hwE' _ hsub
    simp only [List.append_nil] at hpre
    subst hpre
    exact ⟨hwE', hsub⟩
  | cons b bs ih =>
    intro pre w Lh hpre hwpre hwLh hsub
    obtain ⟨uE, huE⟩ := hwE
    have hpre' : pad m = (pre ++ [b]) ++ bs := by rw [← hpre]; simp
    rw [hpre'] at huE
    obtain ⟨v, hv⟩ := walk_prefix_some ext huE
    obtain ⟨w', hw', hxv⟩ := walk_snoc_some ext hv
    rw [hwpre] at hw'
    cases hw'
    -- the step
    have hstep : (stepE ext y0 pad gz F ρ Lh (ext w b)).1 = v ∧
        Sub (stepE ext y0 pad gz F ρ Lh (ext w b)).2 E := by
      rcases hLh : logFind Lh (ext w b) with _ | v'
      · rw [stepE_none ext y0 pad gz hLh]
        obtain ⟨L1, L2, hE, hL1⟩ := logFind_decomp hxv
        have hd : dec ext y0 pad gz F ρ Lh (ext w b) = v := by
          refine dec_eq hπ hinj hpinj hG hS hsub hE hL1 ?_
          intro m' hm'
          obtain ⟨u', hu', b', hb', hx'⟩ := hm'
          have hk : κ u' = κ w := by rw [← hπ u' b', hx', hπ]
          have hd := hG.1 _ _ u' w ⟨m', List.prefix_refl _⟩ (intS_pre hpre) hu' hwpre hk
          rw [hd, hwpre] at hu'
          cases hu'
          exact ⟨w, by rw [hd]; exact hwLh, b', hb', hx'⟩
        rw [hd]
        exact ⟨rfl, sub_snoc hsub hxv⟩
      · rw [stepE_some ext y0 pad gz hLh]
        have := hsub _ _ hLh
        rw [hxv] at this
        cases this
        exact ⟨rfl, hsub⟩
    simp only [chainG]
    rw [runH_query]
    obtain ⟨h1, h2⟩ := hstep
    rw [h1]
    apply ih (pre ++ [b]) v _ (by rw [← hpre]; simp) hv _ h2
    · obtain ⟨R, hR⟩ := stepE_prefix ext y0 pad gz F ρ Lh (ext w b)
      have hf := stepE_find ext y0 pad gz F ρ Lh (ext w b)
      rw [h1] at hf
      rw [walk_snoc, walk_mono ext (by rw [hR]; exact sub_append _ _) hwLh]
      simpa using hf

/-- **Coupling.** If the final log of `D*` in the ideal world is good, then the hybrid world
and the ideal world give `D` the same output. -/
theorem couple (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) (out : Y → Z)
    (hout : ∀ z y, out (gz z y) = z) (F : M → Z) (ρ : X → Y)
    (D : OComp (M ⊕ X) (Z ⊕ Y) Bool) :
    ∀ (pend : List M) (Lh V : List (X × Y)),
      (HP3 ext y0 pad κ (runI ext y0 pad gz F ρ (dstar ext y0 pad D pend) V).2 ∧
        HP1 ext y0 pad (runI ext y0 pad gz F ρ (dstar ext y0 pad D pend) V).2) →
      SL ext y0 pad gz F ρ (runI ext y0 pad gz F ρ (dstar ext y0 pad D pend) V).2 →
      Sub Lh (runI ext y0 pad gz F ρ (dstar ext y0 pad D pend) V).2 →
      (∀ x, logFind V x ≠ none → logFind Lh x ≠ none) →
      (runH ext y0 pad gz F ρ (inlineC (fun m => (chainG ext (pad m) y0).map out) D) Lh).1 =
        (runI ext y0 pad gz F ρ D V).1 := by
  induction D with
  | ret b => intros; rfl
  | query q k ih =>
    intro pend Lh V hG hS hsub hkeys
    cases q with
    | inl m =>
      have hE : runI ext y0 pad gz F ρ (dstar ext y0 pad (OComp.query (.inl m) k) pend) V =
          runI ext y0 pad gz F ρ (dstar ext y0 pad (k (.inl (F m))) (pend ++ [m])) V := by
        simp only [dstar]; rw [runI_inl]
      rw [hE] at hG hS hsub
      have hwE := dstar_walk ext y0 pad gz F ρ (k (.inl (F m))) (pend ++ [m]) V m (by simp)
      obtain ⟨h1, h2⟩ := hyb_chain hπ hinj hpinj hG hS m hwE (pad m) [] y0 Lh (by simp) rfl rfl hsub
      have hz := final_out hπ hinj hpinj hne out hout hG hS h1
      simp only [inlineC]
      rw [runH_bind, runH_map, runI_inl]
      simp only
      rw [hz]
      apply ih _ _ _ _ hG hS h2
      intro x hx
      obtain ⟨R, hR⟩ := runH_prefix ext y0 pad gz F ρ (chainG ext (pad m) y0) Lh
      rw [hR]
      have := hkeys x hx
      rcases h : logFind Lh x with _ | y
      · exact absurd h this
      · rw [logFind_append_some h]; simp
    | inr x =>
      set sI := stepE ext y0 pad gz F ρ V x with hsI
      set sH := stepE ext y0 pad gz F ρ Lh x with hsH
      have hE : runI ext y0 pad gz F ρ (dstar ext y0 pad (OComp.query (.inr x) k) pend) V =
          runI ext y0 pad gz F ρ (dstar ext y0 pad (k (.inr sI.1)) pend) sI.2 := by
        simp only [dstar]; rw [runI_inr]
      rw [hE] at hG hS hsub
      set E := (runI ext y0 pad gz F ρ (dstar ext y0 pad (k (.inr sI.1)) pend) sI.2).2 with hEdef
      obtain ⟨R, hR⟩ := runI_prefix ext y0 pad gz F ρ (dstar ext y0 pad (k (.inr sI.1)) pend) sI.2
      rw [← hEdef] at hR
      have hsubV : Sub sI.2 E := by rw [hR]; exact sub_append _ _
      -- the answers agree, and the invariant is kept
      have key : sH.1 = sI.1 ∧ Sub sH.2 E ∧ (∀ x', logFind sI.2 x' ≠ none → logFind sH.2 x' ≠ none) := by
        have hVsub : Sub V E := sub_trans (by
          obtain ⟨R', hR'⟩ := stepE_prefix ext y0 pad gz F ρ V x
          rw [hR']; exact sub_append _ _) hsubV
        rcases hV : logFind V x with _ | yv
        · have hI := stepE_none ext y0 pad gz (F := F) (ρ := ρ) hV
          have hEx : E = V ++ (x, dec ext y0 pad gz F ρ V x) :: R := by
            rw [hR, hsI, hI]; simp
          have hxE : logFind E x = some (dec ext y0 pad gz F ρ V x) := logFind_of_decomp hEx hV
          rcases hL : logFind Lh x with _ | yh
          · have hH := stepE_none ext y0 pad gz (F := F) (ρ := ρ) hL
            have hd : dec ext y0 pad gz F ρ Lh x = dec ext y0 pad gz F ρ V x := by
              refine dec_eq hπ hinj hpinj hG hS hsub hEx hV ?_
              intro m' hm'
              obtain ⟨u, hu, b, hb, hx⟩ := hm'
              have hcV : Comp ext y0 pad V m' x :=
                ⟨u, hG.2 _ ⟨m', List.prefix_refl _⟩ V R x _ u b hEx hV hu hx, b, hb, hx⟩
              refine comp_mono ext y0 pad ?_ hcV
              intro x' y' h'
              have h1 := hkeys x' (by rw [h']; simp)
              rcases h2 : logFind Lh x' with _ | y''
              · exact absurd h2 h1
              · have e1 := hsub _ _ h2
                rw [hVsub _ _ h'] at e1
                exact e1.symm
            rw [hsH, hsI, hH, hI, hd]
            refine ⟨rfl, ?_, ?_⟩
            · simp only; rw [← hd]; exact sub_snoc hsub (by rw [hd]; exact hxE)
            · intro x' hx'
              simp only at hx' ⊢
              rw [logFind_append] at hx' ⊢
              rcases h3 : logFind V x' with _ | y3
              · rcases h4 : logFind Lh x' with _ | y4
                · rw [h3] at hx'; simpa using hx'
                · simp
              · have := hkeys x' (by rw [h3]; simp)
                rcases h4 : logFind Lh x' with _ | y4
                · exact absurd h4 this
                · simp
          · have hH := stepE_some ext y0 pad gz (F := F) (ρ := ρ) hL
            have e1 := hsub _ _ hL
            rw [hxE] at e1
            cases e1
            rw [hsH, hsI, hH, hI]
            refine ⟨rfl, hsub, ?_⟩
            intro x' hx'
            simp only at hx' ⊢
            rw [logFind_append] at hx'
            rcases h3 : logFind V x' with _ | y3
            · rw [h3] at hx'
              simp only [logFind_single] at hx'
              split_ifs at hx' with hxx
              · subst hxx; rw [hL]; simp
              · simp at hx'
            · exact hkeys x' (by rw [h3]; simp)
        · have hI := stepE_some ext y0 pad gz (F := F) (ρ := ρ) hV
          have := hkeys x (by rw [hV]; simp)
          rcases hL : logFind Lh x with _ | yh
          · exact absurd hL this
          · have hH := stepE_some ext y0 pad gz (F := F) (ρ := ρ) hL
            have e1 := hsub _ _ hL
            rw [hVsub _ _ hV] at e1
            cases e1
            rw [hsH, hsI, hH, hI]
            exact ⟨rfl, hsub, hkeys⟩
      obtain ⟨k1, k2, k3⟩ := key
      simp only [inlineC]
      rw [runH_query, runI_inr, ← hsH, ← hsI, k1]
      exact ih _ pend sH.2 sI.2 hG hS k2 k3

end Couple

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

/-! ## Averages and indicators -/

noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]

theorem prob_eq_avg_ind {Ω : Type} [Fintype Ω] (E : Ω → Prop) :
    prob E = avg (fun ω => ind (E ω)) := by
  classical
  rw [prob_eq_avg]
  rfl

theorem avg_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun x _ => h x)

theorem avg_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_le_const {Ω : Type} [Fintype Ω] {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, f x ≤ c) : avg f ≤ c := by
  have := abs_avg_le (fun x => max (f x) 0) c hc (fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (h x) hc)
  calc avg f ≤ avg (fun x => max (f x) 0) := avg_mono (fun x => le_max_left _ _)
    _ ≤ |avg (fun x => max (f x) 0)| := le_abs_self _
    _ ≤ c := this

theorem avg_eval {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (x : X)
    (φ : Y → ℝ) : avg (fun g : X → Y => φ (g x)) = avg φ := by
  rw [avg_fresh x (fun y _ => φ y) (fun _ _ _ => rfl)]
  congr 1; funext y
  exact avg_const (X := X → Y) (φ y)

theorem prob_mem_le {Y K : Type} [Fintype Y] [DecidableEq K] (κ : Y → K) (A : Finset K)
    {Kc : ℝ} (h : ∀ k, prob (fun y => κ y = k) ≤ 1 / Kc) :
    prob (fun y => κ y ∈ A) ≤ A.card / Kc := by
  classical
  have hsub : Finset.univ.filter (fun y => κ y ∈ A) ⊆
      A.biUnion (fun k => Finset.univ.filter (fun y => κ y = k)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨κ y, hy, rfl⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have e : prob (fun y => κ y ∈ A) ≤ ∑ k ∈ A, prob (fun y => κ y = k) := by
    unfold prob
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    convert (Nat.cast_le (α := ℝ)).mpr hc using 1
    · congr 2; ext y; simp
    · push_cast
      apply Finset.sum_congr rfl
      intro k _
      congr 2; ext y; simp
  calc prob (fun y => κ y ∈ A) ≤ ∑ k ∈ A, prob (fun y => κ y = k) := e
    _ ≤ ∑ _k ∈ A, 1 / Kc := Finset.sum_le_sum (fun k _ => h k)
    _ = A.card / Kc := by simp [div_eq_mul_inv]

/-! ## The bad-event bound -/

section Bad
variable {X Y B M Z K : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)
  (gz : Z → Y → Y) (κ : Y → K) (π : X → K)

/-- Cost of a distinguisher query in primitive calls of the ideal world. -/
def cost01 : M ⊕ X → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem runI_frame (F : M → Z) {α : Type} (D : OComp (M ⊕ X) (Z ⊕ Y) α) :
    ∀ (ρ ρ' : X → Y) (L : List (X × Y)), (∀ x, logFind L x = none → ρ x = ρ' x) →
      runI ext y0 pad gz F ρ D L = runI ext y0 pad gz F ρ' D L := by
  induction D with
  | ret a => intros; rfl
  | query q k ih =>
    intro ρ ρ' L h
    cases q with
    | inl m => rw [runI_inl, runI_inl]; exact ih _ ρ ρ' L h
    | inr x =>
      rw [runI_inr, runI_inr]
      have hs : stepE ext y0 pad gz F ρ L x = stepE ext y0 pad gz F ρ' L x := by
        rcases hx : logFind L x with _ | y
        · rw [stepE_none ext y0 pad gz hx, stepE_none ext y0 pad gz hx]
          have : dec ext y0 pad gz F ρ L x = dec ext y0 pad gz F ρ' L x := by
            unfold dec; rw [h x hx]
          rw [this]
        · rw [stepE_some ext y0 pad gz hx, stepE_some ext y0 pad gz hx]
      rw [hs]
      apply ih
      intro x' hx'
      obtain ⟨R, hR⟩ := stepE_prefix ext y0 pad gz F ρ' L x
      rw [hR] at hx'
      apply h
      rcases h2 : logFind L x' with _ | w
      · rfl
      · rw [logFind_append_some h2] at hx'; cases hx'

variable [DecidableEq K]

/-- The keys a fresh answer must avoid. -/
def avoidS (L : List (X × Y)) : Finset K :=
  insert (κ y0) ((L.map (fun e => κ e.2)).toFinset ∪ (L.map (fun e => π e.1)).toFinset)

theorem fresh_iff (L : List (X × Y)) (y : Y) :
    Fresh y0 κ π L y ↔ κ y ∉ avoidS y0 κ π L := by
  unfold Fresh avoidS
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or,
    not_exists, not_and]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun e he h' => (h e he).1 h'.symm, fun e he h' => (h e he).2 h'.symm⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun e he => ⟨fun h' => h1 e he h'.symm, fun h' => h2 e he h'.symm⟩⟩

theorem avoidS_card (L : List (X × Y)) : (avoidS y0 κ π L).card ≤ 2 * L.length + 1 := by
  unfold avoidS
  calc _ ≤ ((L.map (fun e => κ e.2)).toFinset ∪ (L.map (fun e => π e.1)).toFinset).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (L.map (fun e => κ e.2)).toFinset.card + (L.map (fun e => π e.1)).toFinset.card + 1 := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ (L.map (fun e => κ e.2)).length + (L.map (fun e => π e.1)).length + 1 := by
        gcongr <;> exact List.toFinset_card_le _
    _ = 2 * L.length + 1 := by simp; ring

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem bad_bound {Kc : ℝ} (hKc : 0 < Kc)
    (hκ1 : ∀ k, prob (fun y : Y => κ y = k) ≤ 1 / Kc)
    (hκ2 : ∀ z k, prob (fun y : Y => κ (gz z y) = k) ≤ 1 / Kc) (F : M → Z) {α : Type}
    (D : OComp (M ⊕ X) (Z ⊕ Y) α) :
    ∀ (n : ℕ) (L : List (X × Y)), D.costLE cost01 n →
      avg (fun ρ : X → Y => ind (Good y0 κ π L ∧ ¬ Good y0 κ π (runI ext y0 pad gz F ρ D L).2)) ≤
        n * (2 * L.length + n) / Kc := by
  induction D with
  | ret a =>
    intro n L _
    have : (fun ρ : X → Y => ind (Good y0 κ π L ∧
        ¬ Good y0 κ π (runI ext y0 pad gz F ρ (OComp.ret a) L).2)) = fun _ => 0 := by
      funext ρ; exact ind_neg (fun h => h.2 h.1)
    rw [this]
    apply avg_le_const (by positivity) (fun _ => by positivity)
  | query q k ih =>
    intro n L hD
    obtain ⟨hc, hk⟩ := hD
    cases q with
    | inl m =>
      simp only [runI_inl]
      exact ih _ n L (by simpa [cost01] using hk (.inl (F m)))
    | inr x =>
      have hn : 1 ≤ n := by simpa [cost01] using hc
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hk' : ∀ r, (k r).costLE cost01 n' := fun r => by simpa [cost01] using hk r
      simp only [runI_inr]
      rcases hx : logFind L x with _ | y
      · simp only [stepE_none ext y0 pad gz hx]
        -- the answer as a function of `ρ x`
        set decv : Y → Y := fun y => dec ext y0 pad gz F (fun _ => y) L x with hdecv
        have hd : ∀ ρ : X → Y, dec ext y0 pad gz F ρ L x = decv (ρ x) := fun ρ => rfl
        simp only [hd]
        let Ψ : Y → (X → Y) → ℝ := fun y ρ =>
          ind (Good y0 κ π (L ++ [(x, decv y)]) ∧ ¬ Good y0 κ π
            (runI ext y0 pad gz F ρ (k (.inr (decv y))) (L ++ [(x, decv y)])).2)
        have hpt : ∀ ρ : X → Y, ind (Good y0 κ π L ∧ ¬ Good y0 κ π
            (runI ext y0 pad gz F ρ (k (.inr (decv (ρ x)))) (L ++ [(x, decv (ρ x))])).2) ≤
            ind (¬ Fresh y0 κ π L (decv (ρ x))) + Ψ (ρ x) ρ := by
          intro ρ
          by_cases hb : Good y0 κ π L ∧ ¬ Good y0 κ π
              (runI ext y0 pad gz F ρ (k (.inr (decv (ρ x)))) (L ++ [(x, decv (ρ x))])).2
          · by_cases hf : Fresh y0 κ π L (decv (ρ x))
            · have : Ψ (ρ x) ρ = 1 := ind_pos ⟨(good_snoc y0 κ π).2 ⟨hb.1, hf⟩, hb.2⟩
              rw [this, ind_pos hb]; linarith [ind_nonneg (¬ Fresh y0 κ π L (decv (ρ x)))]
            · rw [ind_pos hb, ind_pos hf]; linarith [ind_nonneg (Ψ (ρ x) ρ = 1),
                show 0 ≤ Ψ (ρ x) ρ from ind_nonneg _]
          · rw [ind_neg hb]
            exact add_nonneg (ind_nonneg _) (ind_nonneg _)
        refine (avg_mono hpt).trans ?_
        rw [avg_add]
        -- first term: the fresh answer hits the avoid set
        have h1 : avg (fun ρ : X → Y => ind (¬ Fresh y0 κ π L (decv (ρ x)))) ≤
            (2 * L.length + 1) / Kc := by
          rw [avg_eval x (fun y => ind (¬ Fresh y0 κ π L (decv y))), ← prob_eq_avg_ind]
          have e : (fun y => ¬ Fresh y0 κ π L (decv y)) =
              (fun y => κ (decv y) ∈ avoidS y0 κ π L) := by
            funext y; rw [fresh_iff]; simp
          rw [e]
          have hc : ((avoidS y0 κ π L).card : ℝ) ≤ 2 * L.length + 1 := by
            exact_mod_cast avoidS_card y0 κ π L
          refine le_trans ?_ (div_le_div_of_nonneg_right hc hKc.le)
          by_cases hcomp : ∃ m, Comp ext y0 pad L m x
          · have : decv = gz (F (Classical.choose hcomp)) := by
              funext y; simp only [hdecv, dec, dif_pos hcomp]
            rw [this]
            exact prob_mem_le (fun y => κ (gz (F (Classical.choose hcomp)) y)) _
              (hκ2 (F (Classical.choose hcomp)))
          · have : decv = id := by
              funext y; simp only [hdecv, dec, dif_neg hcomp, id]
            rw [this]
            exact prob_mem_le κ _ hκ1
        -- second term: resample `ρ x` and use the induction hypothesis
        have h2 : avg (fun ρ : X → Y => Ψ (ρ x) ρ) ≤ n' * (2 * (L.length + 1) + n') / Kc := by
          rw [avg_fresh x Ψ (fun y ρ y' => by
            simp only [Ψ]
            rw [runI_frame ext y0 pad gz F _ (Function.update ρ x y') ρ]
            intro x'' hx''
            apply Function.update_of_ne
            rintro rfl
            rw [logFind_append_none hx] at hx''
            simp [logFind] at hx'')]
          apply avg_le_const (by positivity)
          intro y
          have := ih (.inr (decv y)) n' (L ++ [(x, decv y)]) (hk' _)
          simpa using this
        calc _ ≤ (2 * L.length + 1) / Kc + n' * (2 * (L.length + 1) + n') / Kc := add_le_add h1 h2
          _ = ((n' + 1 : ℕ) : ℝ) * (2 * L.length + (n' + 1 : ℕ)) / Kc := by
            push_cast; ring
      · simp only [stepE_some ext y0 pad gz hx]
        refine (ih _ n' L (hk' _)).trans ?_
        apply div_le_div_of_nonneg_right _ hKc.le
        push_cast
        nlinarith [L.length.cast_nonneg (α := ℝ), n'.cast_nonneg (α := ℝ)]

end Bad

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

section Cost
variable {X Y B M Z : Type} (ext : Y → B → X) (y0 : Y) (pad : M → List B)

theorem liftP_chain_cost (bs : List B) : ∀ y : Y,
    (liftP (M := M) (Z := Z) y0 (chainG ext bs y)).costLE cost01 bs.length := by
  induction bs with
  | nil => intro y; trivial
  | cons b bs ih =>
    intro y
    refine ⟨by simp [cost01], fun r => ?_⟩
    simpa [cost01] using ih _

theorem endPhase_cost (b : Bool) (ms : List M) :
    (endPhase (Z := Z) ext y0 pad ms b).costLE cost01 (ms.map (fun m => (pad m).length)).sum := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    simp only [endPhase, List.map_cons, List.sum_cons]
    exact OC.costLE_bind _ _ _ (liftP_chain_cost ext y0 (pad m) y0) (fun _ => ih)

theorem dstar_cost (D : OComp (M ⊕ X) (Z ⊕ Y) Bool) :
    ∀ (n : ℕ) (pend : List M), D.costLE (Sum.elim (fun m => (pad m).length) (fun _ => 1)) n →
      (dstar ext y0 pad D pend).costLE cost01 (n + (pend.map (fun m => (pad m).length)).sum) := by
  induction D with
  | ret b =>
    intro n pend _
    exact OC.costLE_mono _ _ (endPhase_cost ext y0 pad b pend) (Nat.le_add_left _ _)
  | query q k ih =>
    intro n pend hD
    obtain ⟨hc, hk⟩ := hD
    cases q with
    | inl m =>
      simp only [Sum.elim_inl] at hc hk
      refine ⟨by simp [cost01], fun r => ?_⟩
      have := ih r (n - (pad m).length) (pend ++ [m]) (hk r)
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at this
      simp only [cost01, Sum.elim_inl, Nat.sub_zero]
      exact OC.costLE_mono _ _ this (by omega)
    | inr x =>
      simp only [Sum.elim_inr] at hc hk
      refine ⟨by simp [cost01]; omega, fun r => ?_⟩
      have := ih r (n - 1) pend (hk r)
      simp only [cost01, Sum.elim_inr]
      exact OC.costLE_mono _ _ this (by omega)

end Cost

section Main
variable {X Y B M Z K : Type} [DecidableEq X] {ext : Y → B → X} {pad : M → List B}
  {gz : Z → Y → Y} {κ : Y → K} {π : X → K} [DecidableEq K]
  [Fintype X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]

/-- **Generic hybrid-vs-ideal bound.** -/
theorem gen_main (y0 : Y) (hπ : ∀ y b, π (ext y b) = κ y) (hinj : ∀ y b b', ext y b = ext y b' → b = b')
    (hpinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) (out : Y → Z)
    (hout : ∀ z y, out (gz z y) = z) {Kc : ℝ} (hKc : 0 < Kc)
    (hκ1 : ∀ k, prob (fun y : Y => κ y = k) ≤ 1 / Kc)
    (hκ2 : ∀ z k, prob (fun y : Y => κ (gz z y) = k) ≤ 1 / Kc)
    (D : OComp (M ⊕ X) (Z ⊕ Y) Bool) (N : ℕ)
    (hD : D.costLE (Sum.elim (fun m => (pad m).length) (fun _ => 1)) N) :
    |prob (fun p : (M → Z) × (X → Y) =>
        (runH ext y0 pad gz p.1 p.2 (inlineC (fun m => (chainG ext (pad m) y0).map out) D) []).1
          = true) -
      prob (fun p : (M → Z) × (X → Y) => (runI ext y0 pad gz p.1 p.2 D []).1 = true)| ≤
      (N * N : ℝ) / Kc := by
  have : Nonempty Y := ⟨y0⟩
  refine (sol_until_bad _ _
    (fun p : (M → Z) × (X → Y) => ¬ Good y0 κ π (runI ext y0 pad gz p.1 p.2 (dstar ext y0 pad D []) []).2)
    (fun p hp => by
      rw [couple hπ hinj hpinj hne out hout p.1 p.2 D [] [] [] (good_HP hπ hinj (not_not.mp hp))
        (SL_runI ext y0 pad gz _ (SL_nil ext y0 pad gz p.1 p.2))
        (fun _ _ h => by simp [logFind] at h) (fun x h => by simp [logFind] at h)])).trans ?_
  rw [prob_eq_avg_ind, avg_prod]
  apply avg_le_const (by positivity)
  intro F
  have hc := dstar_cost ext y0 pad D N [] hD
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hc
  have := bad_bound ext y0 pad gz κ π hKc hκ1 hκ2 F (dstar ext y0 pad D []) N [] hc
  simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add] at this
  convert this using 2
  funext ρ
  simp only [and_iff_right (good_nil y0 κ π)]

end Main

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

theorem prob_snd_le {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) (k : β)
    (h : ∀ y, P y → y.2 = k) : prob P ≤ 1 / (Fintype.card β : ℝ) := by
  classical
  unfold prob
  have hs : Finset.univ.filter P ⊆ (Finset.univ : Finset α) ×ˢ {k} := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact h y hy
  have hc := Finset.card_le_card hs
  rw [Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ] at hc
  rw [Fintype.card_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  rcases Nat.eq_zero_or_pos (Fintype.card β) with h1 | hpos'
  · simp [h1]
  have ha : (0:ℝ) < Fintype.card α := by exact_mod_cast hpos
  have hb : (0:ℝ) < Fintype.card β := by exact_mod_cast hpos'
  rw [div_le_div_iff₀ (by push_cast; positivity) hb]
  have : ((Finset.univ.filter P).card : ℝ) ≤ Fintype.card α := by exact_mod_cast hc
  push_cast
  nlinarith

section Sponge
variable {A Cp M : Type} [AddCommGroup A] [DecidableEq A] [Zero Cp] [DecidableEq Cp]

/-- The sponge's step on states. -/
def spExt : A × Cp → A → A × Cp := fun y p => (y.1 + p, y.2)

theorem absorb_eq (ps : List A) : ∀ s : A × Cp,
    absorb ps s = (chainG spExt ps s).map Prod.fst := by
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih =>
    intro s
    simp only [absorb, chainG, OComp.map, OC.bind_query]
    congr 1; funext s'; exact ih s'

theorem spongeWalk_eq (L : List ((A × Cp) × (A × Cp))) (ps : List A) : ∀ s : A × Cp,
    spongeWalk L ps s = walk spExt L ps s := by
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih =>
    intro s
    simp only [spongeWalk, walk, spExt]
    rcases logFind L (s.1 + p, s.2) with _ | w
    · rfl
    · exact ih w

theorem spongeComp_eq (pad : M → List A) :
    (fun (log : List ((A × Cp) × (A × Cp))) m q => SpongeCompletes log pad m q) =
      Comp spExt ((0 : A), (0 : Cp)) pad := by
  funext L m x
  apply propext
  unfold SpongeCompletes Comp
  simp only [spongeWalk_eq, spExt]

end Sponge

theorem sponge_main {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] [Fintype M] [DecidableEq M]
    (pad : M → List A) (hinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log s, ((spongeSim (Cp := Cp) pad).step ρ log s).depthLE 1) ∧
    ∀ (N : ℕ) (D : Dist (A × Cp) (A × Cp) M A), D.costLE (spongeCost pad) N →
      advIndiff (sponge pad) (spongeSim pad) D ≤ (N * (N + 1) : ℝ) / Fintype.card Cp := by
  refine ⟨spongeSim_depth pad, fun N D hD => ?_⟩
  have hCp : (0 : ℝ) < Fintype.card Cp := by exact_mod_cast Fintype.card_pos (α := Cp)
  have hstep : ∀ ρ : A × Cp → A × Cp, (spongeSim (Cp := Cp) pad).step ρ =
      lazyStep (Comp spExt ((0 : A), (0 : Cp)) pad) (fun (z : A) (y : A × Cp) => (z, y.2)) ρ := by
    intro ρ; have := spongeSim_step (Cp := Cp) pad ρ; rw [spongeComp_eq] at this; exact this
  have hC : sponge (Cp := Cp) pad = fun m => (chainG spExt (pad m) ((0 : A), (0 : Cp))).map Prod.fst := by
    funext m; exact absorb_eq _ _
  have hgen := gen_main (ext := spExt) (pad := pad) (gz := fun (z : A) (y : A × Cp) => (z, y.2))
    (κ := Prod.snd) (π := Prod.snd) ((0 : A), (0 : Cp)) (fun y b => rfl)
    (fun y b b' h => by simpa [spExt] using congrArg Prod.fst h) hinj hne Prod.fst (fun z y => rfl)
    hCp (fun k => prob_snd_le _ k (fun y h => h)) (fun z k => prob_snd_le _ k (fun y h => h))
    D N hD
  unfold advIndiff
  rw [sol_sponge_hybrid]
  have e1 : ∀ (F : M → A) (ρ : A × Cp → A × Cp), hybOut (sponge pad) (spongeSim pad) D F ρ =
      (runH spExt ((0 : A), (0 : Cp)) pad (fun (z : A) (y : A × Cp) => (z, y.2)) F ρ
        (inlineC (fun m => (chainG spExt (pad m) ((0 : A), (0 : Cp))).map Prod.fst) D) []).1 := by
    intro F ρ
    have h1 := inlineC_sim (sponge pad) (spongeSim (Cp := Cp) pad) ρ D []
    unfold hybOut
    erw [h1, hstep, hC]
    rfl
  have e2 : ∀ (F : M → A) (ρ : A × Cp → A × Cp), idealOut (spongeSim pad) D F ρ =
      (runI spExt ((0 : A), (0 : Cp)) pad (fun (z : A) (y : A × Cp) => (z, y.2)) F ρ D []).1 := by
    intro F ρ
    unfold idealOut runI
    have : simH (spongeSim (Cp := Cp) pad) ρ =
        idealH spExt ((0 : A), (0 : Cp)) pad (fun (z : A) (y : A × Cp) => (z, y.2)) ρ := by
      funext st q
      cases q with
      | inl m => rfl
      | inr x =>
        show OComp.map _ ((spongeSim (Cp := Cp) pad).step ρ st x) = _
        rw [hstep]; rfl
    rw [this]; rfl
  refine le_trans (le_of_eq ?_) hgen |>.trans ?_
  · congr 2
    · congr 1; funext p; exact congrArg (fun b => b = true) (e1 p.1 p.2)
    · congr 1; funext p; exact congrArg (fun b => b = true) (e2 p.1 p.2)
  apply div_le_div_of_nonneg_right _ hCp.le
  nlinarith [N.cast_nonneg (α := ℝ)]

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

section MDGen
variable {S B : Type}

/-- The MD step. -/
def mdExt : S → B → S × B := fun s b => (s, b)

theorem chain_eq (bs : List B) : ∀ s : S, chain bs s = chainG mdExt bs s := by
  induction bs with
  | nil => intro s; rfl
  | cons b bs ih =>
    intro s
    simp only [chain, chainG, mdExt]
    congr 1; funext s'; exact ih s'

variable [DecidableEq S] [DecidableEq B]

theorem mdWalk_eq (L : List ((S × B) × S)) (bs : List B) : ∀ s : S,
    mdWalk L bs s = walk mdExt L bs s := by
  induction bs with
  | nil => intro s; rfl
  | cons b bs ih =>
    intro s
    simp only [mdWalk, walk, mdExt]
    rcases logFind L (s, b) with _ | w
    · rfl
    · exact ih w

theorem mdComp_eq {M : Type} (iv : S) (pad : M → List B) :
    (fun (log : List ((S × B) × S)) m q => MDCompletes log iv pad m q) = Comp mdExt iv pad := by
  funext L m x
  apply propext
  unfold MDCompletes Comp
  simp only [mdWalk_eq, mdExt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, h2, rfl⟩
  · rintro ⟨u, h1, b, h2, rfl⟩; exact ⟨h1, h2⟩

end MDGen

theorem chop_main {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (hinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log q, ((chopSim iv pad).step ρ log q).depthLE 1) ∧
    ∀ (σ : ℕ) (D : Dist ((Z × T) × B) (Z × T) M Z), D.costLE (mdCost pad) σ →
      advIndiff (chopC iv pad) (chopSim iv pad) D ≤ (σ * (σ + 1) : ℝ) / Fintype.card T := by
  refine ⟨chopSim_depth iv pad, fun N D hD => ?_⟩
  have : Nonempty T := ⟨iv.2⟩
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hstep : ∀ ρ : (Z × T) × B → Z × T, (chopSim iv pad).step ρ =
      lazyStep (Comp mdExt iv pad) (fun (z : Z) (y : Z × T) => (z, y.2)) ρ := by
    intro ρ; have := chopSim_step iv pad ρ; rw [mdComp_eq] at this; exact this
  have hC : chopC iv pad = fun m => (chainG mdExt (pad m) iv).map Prod.fst := by
    funext m; unfold chopC; rw [chain_eq]
  have hgen := gen_main (ext := mdExt) (pad := pad) (gz := fun (z : Z) (y : Z × T) => (z, y.2))
    (κ := id) (π := Prod.fst) iv (fun y b => rfl)
    (fun y b b' h => by simpa [mdExt] using congrArg Prod.snd h) hinj hne Prod.fst (fun z y => rfl)
    hT (fun k => prob_snd_le _ k.2 (fun y h => by simp only [id] at h; rw [h]))
    (fun z k => prob_snd_le _ k.2 (fun y h => by simp only [id] at h; rw [← h]))
    D N hD
  unfold advIndiff
  rw [sol_chop_hybrid]
  have e1 : ∀ (F : M → Z) (ρ : (Z × T) × B → Z × T), hybOut (chopC iv pad) (chopSim iv pad) D F ρ =
      (runH mdExt iv pad (fun (z : Z) (y : Z × T) => (z, y.2)) F ρ
        (inlineC (fun m => (chainG mdExt (pad m) iv).map Prod.fst) D) []).1 := by
    intro F ρ
    have h1 := inlineC_sim (chopC iv pad) (chopSim iv pad) ρ D []
    unfold hybOut
    erw [h1, hstep, hC]
    rfl
  have e2 : ∀ (F : M → Z) (ρ : (Z × T) × B → Z × T), idealOut (chopSim iv pad) D F ρ =
      (runI mdExt iv pad (fun (z : Z) (y : Z × T) => (z, y.2)) F ρ D []).1 := by
    intro F ρ
    unfold idealOut runI
    have : simH (chopSim iv pad) ρ =
        idealH mdExt iv pad (fun (z : Z) (y : Z × T) => (z, y.2)) ρ := by
      funext st q
      cases q with
      | inl m => rfl
      | inr x =>
        show OComp.map _ ((chopSim iv pad).step ρ st x) = _
        rw [hstep]; rfl
    rw [this]; rfl
  refine le_trans (le_of_eq ?_) hgen |>.trans ?_
  · congr 2
    · congr 1; funext p; exact congrArg (fun b => b = true) (e1 p.1 p.2)
    · congr 1; funext p; exact congrArg (fun b => b = true) (e2 p.1 p.2)
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [N.cast_nonneg (α := ℝ)]

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

section GoodC
variable {X Y B M K : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)
  (κ : Y → K) (π : X → K)

/-- Only answers to non-completing queries are required to be fresh. -/
def GoodC (E : List (X × Y)) : Prop :=
  ∀ L1 e L2, E = L1 ++ e :: L2 → (¬ ∃ m, Comp ext y0 pad L1 m e.1) → Fresh y0 κ π L1 e.2

theorem goodC_nil : GoodC ext y0 pad κ π ([] : List (X × Y)) := by
  intro L1 e L2 h
  cases L1 <;> simp at h

theorem goodC_snoc {L : List (X × Y)} {e : X × Y} :
    GoodC ext y0 pad κ π (L ++ [e]) ↔
      GoodC ext y0 pad κ π L ∧ ((¬ ∃ m, Comp ext y0 pad L m e.1) → Fresh y0 κ π L e.2) := by
  constructor
  · intro h
    exact ⟨fun L1 e' L2 h' => h L1 e' (L2 ++ [e]) (by rw [h']; simp), h L e [] (by simp)⟩
  · rintro ⟨h1, h2⟩ L1 e' L2 h'
    rcases snoc_decomp h' with ⟨-, hL1, he⟩ | ⟨L2', -, hL⟩
    · rw [hL1, he]; exact h2
    · exact h1 L1 e' L2' hL

end GoodC

section MDStruct
variable {S B M : Type} [DecidableEq S] [DecidableEq B] (iv : S) (pad : M → List B)

local notation "mE" => (fun (s : S) (b : B) => (s, b))

theorem nopf (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) {bs : List B} {m'' : M}
    (hI : IntS pad bs) (h : pad m'' <+: bs) : False := by
  obtain ⟨m, hm⟩ := hI
  have h1 : pad m'' <+: pad m := (h.trans hm).trans (List.dropLast_prefix _)
  have := hpf _ _ h1
  subst this
  have h2 := (h.trans hm).length_le
  have h3 : (pad m'').length ≠ 0 := by simpa using hne m''
  simp at h2
  omega

theorem intS_prefix {bs l : List B} (h : IntS pad (bs ++ l)) : IntS pad bs := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, (List.prefix_append _ _).trans hm⟩

theorem walk_vals (P : List ((S × B) × S)) (bs : List B) :
    ∀ s0 s, walk mE P bs s0 = some s → s = s0 ∨ ∃ e ∈ P, e.2 = s := by
  induction bs with
  | nil => intro s0 s h; simp [walk] at h; exact Or.inl h.symm
  | cons b bs ih =>
    intro s0 s h
    simp only [walk] at h
    rcases h1 : logFind P (s0, b) with _ | v
    · rw [h1] at h; cases h
    · rw [h1] at h
      rcases ih v s h with h2 | h2
      · subst h2; exact Or.inr ⟨_, logFind_mem h1, rfl⟩
      · exact Or.inr h2

theorem walk_split (P : List ((S × B) × S)) (x : S × B) (y : S) (hx : logFind P x = none)
    (bs : List B) : ∀ s0 u, walk mE (P ++ [(x, y)]) bs s0 = some u →
      walk mE P bs s0 = some u ∨ ∃ bs1 b bs2 s1, bs = bs1 ++ b :: bs2 ∧
        walk mE P bs1 s0 = some s1 ∧ (s1, b) = x ∧ walk mE (P ++ [(x, y)]) bs2 y = some u := by
  induction bs with
  | nil => intro s0 u h; exact Or.inl h
  | cons b bs ih =>
    intro s0 u h
    simp only [walk] at h
    rcases h1 : logFind P (s0, b) with _ | v
    · rw [logFind_append_none h1, logFind_single] at h
      split_ifs at h with hxx
      · simp only [Option.bind_some] at h
        right
        exact ⟨[], b, bs, s0, rfl, rfl, hxx.symm, h⟩
      · simp at h
    · rw [logFind_append_some h1] at h
      simp only [Option.bind_some] at h
      rcases ih v u h with h2 | ⟨bs1, b', bs2, s1, e1, e2, e3, e4⟩
      · left; simp only [walk, h1, Option.bind_some]; exact h2
      · right
        refine ⟨b :: bs1, b', bs2, s1, by rw [e1]; rfl, ?_, e3, e4⟩
        simp only [walk, h1, Option.bind_some]; exact e2

theorem walk_after_fresh (P : List ((S × B) × S)) (x : S × B) (y : S) (hx : logFind P x = none)
    (hy1 : y ≠ x.1) (hy2 : ∀ e ∈ P, y ≠ e.1.1) (bs : List B) (u : S)
    (h : walk mE (P ++ [(x, y)]) bs y = some u) : bs = [] ∧ u = y := by
  cases bs with
  | nil => simp [walk] at h; exact ⟨rfl, h.symm⟩
  | cons b bs =>
    exfalso
    simp only [walk] at h
    rcases h1 : logFind P (y, b) with _ | v
    · rw [logFind_append_none h1, logFind_single] at h
      split_ifs at h with hxx
      · exact hy1 (by rw [hxx])
      · simp at h
    · exact hy2 _ (logFind_mem h1) rfl

/-- The structure invariant for MD logs. -/
def MDClaim (P : List ((S × B) × S)) : Prop :=
  (∀ bs1 bs2 u, IntS pad bs1 → IntS pad bs2 → walk mE P bs1 iv = some u →
      walk mE P bs2 iv = some u → bs1 = bs2) ∧
  (∀ bs b w u L1 L2, IntS pad (bs ++ [b]) → walk mE P bs iv = some w →
      P = L1 ++ ((w, b), u) :: L2 → logFind L1 (w, b) = none →
      ¬ ∃ m, Comp mE iv pad L1 m (w, b))

theorem mdClaim_nil : MDClaim iv pad [] := by
  refine ⟨fun bs1 bs2 u _ _ h1 h2 => ?_, fun bs b w u L1 L2 _ _ h => by cases L1 <;> simp at h⟩
  cases bs1 with
  | cons b _ => simp [walk, logFind] at h1
  | nil =>
    cases bs2 with
    | cons b _ => simp [walk, logFind] at h2
    | nil => rfl

theorem mdClaim_snoc (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) (P : List ((S × B) × S))
    (x : S × B) (y : S) (hP : MDClaim iv pad P) (hx : logFind P x = none)
    (hfr : (¬ ∃ m, Comp mE iv pad P m x) → Fresh iv id Prod.fst P y) :
    MDClaim iv pad (P ++ [(x, y)]) := by
  obtain ⟨hQ, hN⟩ := hP
  -- in the completing case no interior walk uses the new entry
  have noUse : (∃ m, Comp mE iv pad P m x) → ∀ bs u, IntS pad bs →
      walk mE (P ++ [(x, y)]) bs iv = some u → walk mE P bs iv = some u := by
    rintro ⟨m'', s'', hs'', b'', hb'', hx''⟩ bs u hI hw
    rcases walk_split P x y hx bs iv u hw with h | ⟨bs1, b, bs2, s1, e1, e2, e3, -⟩
    · exact h
    · exfalso
      have := e3.trans hx''.symm
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hd := hQ bs1 _ s1 (intS_prefix pad (l := b :: bs2) (by rw [← e1]; exact hI))
        ⟨m'', List.prefix_refl _⟩ e2 hs''
      have hpad : pad m'' = bs1 ++ [b] := by
        rw [← List.dropLast_append_getLast? _ hb'', ← hd]
      exact nopf pad hpf hne hI (by rw [hpad, e1]; exact ⟨bs2, by simp⟩)
  -- in the non-completing case the new answer is fresh, so walks through it end there
  have endUse : (¬ ∃ m, Comp mE iv pad P m x) → ∀ bs u, walk mE (P ++ [(x, y)]) bs iv = some u →
      walk mE P bs iv = some u ∨ ∃ c b s1, bs = c ++ [b] ∧ walk mE P c iv = some s1 ∧
        (s1, b) = x ∧ u = y := by
    intro hnc bs u hw
    obtain ⟨hy0, hyP⟩ := hfr hnc
    rcases walk_split P x y hx bs iv u hw with h | ⟨bs1, b, bs2, s1, e1, e2, e3, e4⟩
    · exact Or.inl h
    · right
      have hy1 : y ≠ x.1 := by
        rw [← e3]
        rcases walk_vals P bs1 iv s1 e2 with h | ⟨e, he, h⟩
        · rw [h]; exact hy0
        · rw [← h]; exact (hyP e he).1
      obtain ⟨rfl, rfl⟩ := walk_after_fresh P x y hx hy1 (fun e he => (hyP e he).2) bs2 u e4
      exact ⟨bs1, b, s1, e1, e2, e3, rfl⟩
  constructor
  · intro bs1 bs2 u hI1 hI2 hw1 hw2
    by_cases hc : ∃ m, Comp mE iv pad P m x
    · exact hQ bs1 bs2 u hI1 hI2 (noUse hc bs1 u hI1 hw1) (noUse hc bs2 u hI2 hw2)
    · obtain ⟨hy0, hyP⟩ := hfr hc
      have notOld : ∀ bs, walk mE P bs iv = some y → False := by
        intro bs h
        rcases walk_vals P bs iv y h with h | ⟨e, he, h⟩
        · exact hy0 h
        · exact (hyP e he).1 h.symm
      rcases endUse hc bs1 u hw1 with h1 | ⟨c1, b1, s1, e1, f1, g1, rfl⟩ <;>
        rcases endUse hc bs2 u hw2 with h2 | ⟨c2, b2, s2, e2, f2, g2, h2'⟩
      · exact hQ bs1 bs2 u hI1 hI2 h1 h2
      · subst h2'; exact (notOld _ h1).elim
      · exact (notOld _ h2).elim
      · have := g1.trans g2.symm
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        have := hQ c1 c2 s1 (intS_prefix pad (by rw [← e1]; exact hI1))
          (intS_prefix pad (by rw [← e2]; exact hI2)) f1 f2
        rw [e1, e2, this]
  · intro bs b w u L1 L2 hI hw hE hL1
    rcases snoc_decomp hE with ⟨-, hL1', he⟩ | ⟨L2', -, hP⟩
    · -- the new entry itself
      simp only [Prod.mk.injEq] at he
      obtain ⟨hxe, -⟩ := he
      subst hL1'
      rintro ⟨m'', s'', hs'', b'', hb'', hx''⟩
      have hc : ∃ m, Comp mE iv pad L1 m x := ⟨m'', s'', hs'', b'', hb'', hx''.trans hxe⟩
      have hw' := noUse hc bs w (intS_prefix pad hI) hw
      have := hx''
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hd := hQ bs _ s'' (intS_prefix pad hI) ⟨m'', List.prefix_refl _⟩ hw' hs''
      have hpad : pad m'' = bs ++ [b''] := by rw [← List.dropLast_append_getLast? _ hb'', ← hd]
      exact nopf pad hpf hne hI (by rw [hpad])
    · -- an old entry
      have hw' : walk mE P bs iv = some w := by
        by_cases hc : ∃ m, Comp mE iv pad P m x
        · exact noUse hc bs w (intS_prefix pad hI) hw
        · rcases endUse hc bs w hw with h | ⟨c, b0, s1, -, -, -, rfl⟩
          · exact h
          · exact ((hfr hc).2 ((w, b), u) (by rw [hP]; simp)).2 rfl |>.elim
      exact hN bs b w u L1 L2' hI hw' hP hL1

theorem mdClaim_all (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) (E : List ((S × B) × S))
    (hk : ∀ L1 x y L2, E = L1 ++ (x, y) :: L2 → logFind L1 x = none)
    (hG : GoodC mE iv pad id Prod.fst E) : MDClaim iv pad E := by
  induction E using List.reverseRecOn with
  | nil => exact mdClaim_nil iv pad
  | append_singleton P e ih =>
    obtain ⟨x, y⟩ := e
    have hG' := (goodC_snoc _ _ _ _ _).1 hG
    exact mdClaim_snoc iv pad hpf hne P x y
      (ih (fun L1 a c L2 h => hk L1 a c (L2 ++ [(x, y)]) (by rw [h]; simp)) hG'.1)
      (hk P x y [] (by simp)) hG'.2

theorem md_HP (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) (E : List ((S × B) × S))
    (hk : ∀ L1 x y L2, E = L1 ++ (x, y) :: L2 → logFind L1 x = none)
    (hG : GoodC mE iv pad id Prod.fst E) : HP3 mE iv pad id E ∧ HP1 mE iv pad E := by
  obtain ⟨hQ, hN⟩ := mdClaim_all iv pad hpf hne E hk hG
  refine ⟨fun bs1 bs2 u1 u2 hI1 hI2 h1 h2 hk' => ?_, ?_⟩
  · simp only [id] at hk'; subst hk'; exact hQ bs1 bs2 u1 hI1 hI2 h1 h2
  · -- order, as in `p1`
    have hFr : ∀ bs b w u L1 L2, IntS pad (bs ++ [b]) → walk mE E bs iv = some w →
        E = L1 ++ ((w, b), u) :: L2 → logFind L1 (w, b) = none → Fresh iv id Prod.fst L1 u :=
      fun bs b w u L1 L2 hI hw hE hL1 => hG L1 _ L2 hE (hN bs b w u L1 L2 hI hw hE hL1)
    intro bs
    induction bs using List.reverseRecOn with
    | nil => intro _ L1 L2 x y u b _ _ hw _; simpa [walk] using hw
    | append_singleton bs' b' ih =>
      intro hI L1 L2 x y u b hE hL1 hw hx
      obtain ⟨w, hw', hx'⟩ := walk_snoc_some mE hw
      have hxE : logFind E x = some y := logFind_of_decomp hE hL1
      have key : logFind L1 (w, b') = some u := by
        rcases h1 : logFind L1 (w, b') with _ | u''
        · exfalso
          by_cases hxx : (w, b') = x
          · rw [hxx, hxE] at hx'
            cases hx'
            rw [← hx] at hxx
            simp only [Prod.mk.injEq] at hxx
            obtain ⟨rfl, -⟩ := hxx
            have := hQ bs' (bs' ++ [b']) w (intS_prefix pad hI) hI hw' hw
            have := congrArg List.length this
            simp at this
          · have h2 : logFind L2 (w, b') = some u := by
              rw [hE, logFind_append_none h1] at hx'
              simpa [logFind, Ne.symm hxx] using hx'
            obtain ⟨L3, L4, hL2, hL3⟩ := logFind_decomp h2
            have hE' : E = (L1 ++ (x, y) :: L3) ++ ((w, b'), u) :: L4 := by
              rw [hE, hL2]; simp
            have hn : logFind (L1 ++ (x, y) :: L3) (w, b') = none := by
              rw [logFind_append_none h1]; simp [logFind, Ne.symm hxx, hL3]
            have := ((hFr bs' b' w u _ L4 hI hw' hE' hn).2 (x, y) (by simp)).2
            apply this
            rw [← hx]; rfl
        · have : logFind E (w, b') = some u'' := by
            rw [hE]; exact logFind_append_some h1 _
          rw [hx'] at this
          cases this
          rfl
      obtain ⟨L1a, L1b, hL1', hL1a⟩ := logFind_decomp key
      have hE' : E = L1a ++ ((w, b'), u) :: (L1b ++ (x, y) :: L2) := by rw [hE, hL1']; simp
      have := ih (intS_prefix pad hI) L1a _ (w, b') u w b' hE' hL1a hw' rfl
      have hsub : Sub L1a L1 := by rw [hL1']; exact sub_append _ _
      rw [walk_snoc, walk_mono mE hsub this]
      simpa using key

end MDStruct

end G
end Sol
end CityIndiff


namespace CityIndiff
namespace Sol
namespace G

set_option linter.unusedSectionVars false

section BadC
variable {X Y B M Z K : Type} [DecidableEq X] (ext : Y → B → X) (y0 : Y) (pad : M → List B)
  (gz : Z → Y → Y) (κ : Y → K) (π : X → K) [DecidableEq K] [Fintype X] [Fintype Y] [Nonempty Y]

theorem bad_boundC {Kc : ℝ} (hKc : 0 < Kc)
    (hκ1 : ∀ k, prob (fun y : Y => κ y = k) ≤ 1 / Kc) (F : M → Z) {α : Type}
    (D : OComp (M ⊕ X) (Z ⊕ Y) α) :
    ∀ (n : ℕ) (L : List (X × Y)), D.costLE cost01 n →
      avg (fun ρ : X → Y => ind (GoodC ext y0 pad κ π L ∧
        ¬ GoodC ext y0 pad κ π (runI ext y0 pad gz F ρ D L).2)) ≤ n * (2 * L.length + n) / Kc := by
  induction D with
  | ret a =>
    intro n L _
    have : (fun ρ : X → Y => ind (GoodC ext y0 pad κ π L ∧
        ¬ GoodC ext y0 pad κ π (runI ext y0 pad gz F ρ (OComp.ret a) L).2)) = fun _ => 0 := by
      funext ρ; exact ind_neg (fun h => h.2 h.1)
    rw [this]
    apply avg_le_const (by positivity) (fun _ => by positivity)
  | query q k ih =>
    intro n L hD
    obtain ⟨hc, hk⟩ := hD
    cases q with
    | inl m =>
      simp only [runI_inl]
      exact ih _ n L (by simpa [cost01] using hk (.inl (F m)))
    | inr x =>
      have hn : 1 ≤ n := by simpa [cost01] using hc
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hk' : ∀ r, (k r).costLE cost01 n' := fun r => by simpa [cost01] using hk r
      simp only [runI_inr]
      rcases hx : logFind L x with _ | y
      · simp only [stepE_none ext y0 pad gz hx]
        set decv : Y → Y := fun y => dec ext y0 pad gz F (fun _ => y) L x with hdecv
        have hd : ∀ ρ : X → Y, dec ext y0 pad gz F ρ L x = decv (ρ x) := fun ρ => rfl
        simp only [hd]
        set chk : Prop := ¬ ∃ m, Comp ext y0 pad L m x with hchk
        let Ψ : Y → (X → Y) → ℝ := fun y ρ =>
          ind (GoodC ext y0 pad κ π (L ++ [(x, decv y)]) ∧ ¬ GoodC ext y0 pad κ π
            (runI ext y0 pad gz F ρ (k (.inr (decv y))) (L ++ [(x, decv y)])).2)
        have hpt : ∀ ρ : X → Y, ind (GoodC ext y0 pad κ π L ∧ ¬ GoodC ext y0 pad κ π
            (runI ext y0 pad gz F ρ (k (.inr (decv (ρ x)))) (L ++ [(x, decv (ρ x))])).2) ≤
            ind (chk ∧ ¬ Fresh y0 κ π L (decv (ρ x))) + Ψ (ρ x) ρ := by
          intro ρ
          by_cases hb : GoodC ext y0 pad κ π L ∧ ¬ GoodC ext y0 pad κ π
              (runI ext y0 pad gz F ρ (k (.inr (decv (ρ x)))) (L ++ [(x, decv (ρ x))])).2
          · by_cases hf : chk → Fresh y0 κ π L (decv (ρ x))
            · have : Ψ (ρ x) ρ = 1 := ind_pos ⟨(goodC_snoc ext y0 pad κ π).2 ⟨hb.1, hf⟩, hb.2⟩
              rw [this, ind_pos hb]; linarith [ind_nonneg (chk ∧ ¬ Fresh y0 κ π L (decv (ρ x)))]
            · have hf' : chk ∧ ¬ Fresh y0 κ π L (decv (ρ x)) := by
                by_contra hh; exact hf (fun h1 => by by_contra h2; exact hh ⟨h1, h2⟩)
              rw [ind_pos hb, ind_pos hf']; linarith [show 0 ≤ Ψ (ρ x) ρ from ind_nonneg _]
          · rw [ind_neg hb]
            exact add_nonneg (ind_nonneg _) (ind_nonneg _)
        refine (avg_mono hpt).trans ?_
        rw [avg_add]
        have h1 : avg (fun ρ : X → Y => ind (chk ∧ ¬ Fresh y0 κ π L (decv (ρ x)))) ≤
            (2 * L.length + 1) / Kc := by
          rw [avg_eval x (fun y => ind (chk ∧ ¬ Fresh y0 κ π L (decv y))), ← prob_eq_avg_ind]
          by_cases hcomp : chk
          · have : decv = id := by
              funext y; simp only [hdecv, dec, dif_neg hcomp, id]
            have e : (fun y => chk ∧ ¬ Fresh y0 κ π L (decv y)) =
                (fun y => κ y ∈ avoidS y0 κ π L) := by
              funext y; rw [this, fresh_iff]; simp [hcomp]
            rw [e]
            have hc : ((avoidS y0 κ π L).card : ℝ) ≤ 2 * L.length + 1 := by
              exact_mod_cast avoidS_card y0 κ π L
            exact (prob_mem_le κ _ hκ1).trans (div_le_div_of_nonneg_right hc hKc.le)
          · have e : (fun y => chk ∧ ¬ Fresh y0 κ π L (decv y)) = (fun _ => False) := by
              funext y; simp [hcomp]
            rw [e]
            have : prob (fun _ : Y => False) = 0 := by unfold prob; simp
            rw [this]; positivity
        have h2 : avg (fun ρ : X → Y => Ψ (ρ x) ρ) ≤ n' * (2 * (L.length + 1) + n') / Kc := by
          rw [avg_fresh x Ψ (fun y ρ y' => by
            simp only [Ψ]
            rw [runI_frame ext y0 pad gz F _ (Function.update ρ x y') ρ]
            intro x'' hx''
            apply Function.update_of_ne
            rintro rfl
            rw [logFind_append_none hx] at hx''
            simp [logFind] at hx'')]
          apply avg_le_const (by positivity)
          intro y
          have := ih (.inr (decv y)) n' (L ++ [(x, decv y)]) (hk' _)
          simpa using this
        calc _ ≤ (2 * L.length + 1) / Kc + n' * (2 * (L.length + 1) + n') / Kc := add_le_add h1 h2
          _ = ((n' + 1 : ℕ) : ℝ) * (2 * L.length + (n' + 1 : ℕ)) / Kc := by
            push_cast; ring
      · simp only [stepE_some ext y0 pad gz hx]
        refine (ih _ n' L (hk' _)).trans ?_
        apply div_le_div_of_nonneg_right _ hKc.le
        push_cast
        nlinarith [L.length.cast_nonneg (α := ℝ), n'.cast_nonneg (α := ℝ)]

end BadC

theorem map_id' {Q R α : Type} (P : OComp Q R α) : P.map id = P := by
  induction P with
  | ret a => rfl
  | query q k ih => simp only [OComp.map, OC.bind_query] at ih ⊢; congr 1; funext r; exact ih r

theorem md_main {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log q, ((mdSim iv pad).step ρ log q).depthLE 1) ∧
    ∀ (σ : ℕ) (D : Dist (S × B) S M S), D.costLE (mdCost pad) σ →
      advIndiff (mdC iv pad) (mdSim iv pad) D ≤ (σ * (σ + 1) : ℝ) / Fintype.card S := by
  refine ⟨mdSim_depth iv pad, fun N D hD => ?_⟩
  have : Nonempty S := ⟨iv⟩
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hpinj : Function.Injective pad := fun m m' h => hpf m m' (by rw [h])
  have hstep : ∀ ρ : S × B → S, (mdSim iv pad).step ρ =
      lazyStep (Comp mdExt iv pad) (fun (z : S) (_ : S) => z) ρ := by
    intro ρ
    rw [← mdComp_eq]
    rfl
  have hC : mdC iv pad = fun m => (chainG mdExt (pad m) iv).map id := by
    funext m; unfold mdC; rw [chain_eq, map_id']
  have hκ1 : ∀ k, prob (fun y : S => id y = k) ≤ 1 / (Fintype.card S : ℝ) := by
    intro k
    have := prob_snd_le (α := Unit) (fun y : Unit × S => y.2 = k) k (fun y h => h)
    have e := prob_congr_equiv (Equiv.punitProd S).symm (fun y : Unit × S => y.2 = k)
    simp only [id]
    rw [← e] at this
    simpa using this
  -- the bad event
  have key : |prob (fun p : (M → S) × (S × B → S) =>
        (runH mdExt iv pad (fun (z : S) (_ : S) => z) p.1 p.2
          (inlineC (fun m => (chainG mdExt (pad m) iv).map id) D) []).1 = true) -
      prob (fun p : (M → S) × (S × B → S) =>
        (runI mdExt iv pad (fun (z : S) (_ : S) => z) p.1 p.2 D []).1 = true)| ≤
      (N * N : ℝ) / Fintype.card S := by
    refine (sol_until_bad _ _
      (fun p : (M → S) × (S × B → S) => ¬ GoodC mdExt iv pad id Prod.fst
        (runI mdExt iv pad (fun (z : S) (_ : S) => z) p.1 p.2 (dstar mdExt iv pad D []) []).2)
      (fun p hp => by
        have hSL := SL_runI mdExt iv pad (fun (z : S) (_ : S) => z) (dstar mdExt iv pad D [])
          (SL_nil mdExt iv pad (fun (z : S) (_ : S) => z) p.1 p.2)
        rw [couple (ext := mdExt) (κ := id) (π := Prod.fst) (fun y b => rfl)
          (fun y b b' h => by simpa [mdExt] using congrArg Prod.snd h) hpinj hne id (fun z y => rfl)
          p.1 p.2 D [] [] []
          (md_HP iv pad hpf hne _ (fun L1 x y L2 h => (hSL L1 x y L2 h).1) (not_not.mp hp)) hSL
          (fun _ _ h => by simp [logFind] at h) (fun x h => by simp [logFind] at h)])).trans ?_
    rw [prob_eq_avg_ind, avg_prod]
    apply avg_le_const (by positivity)
    intro F
    have hc := dstar_cost mdExt iv pad D N [] hD
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hc
    have := bad_boundC mdExt iv pad (fun (z : S) (_ : S) => z) id Prod.fst hS hκ1 F
      (dstar mdExt iv pad D []) N [] hc
    simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add] at this
    convert this using 2
    funext ρ
    simp only [and_iff_right (goodC_nil mdExt iv pad id Prod.fst)]
  unfold advIndiff
  rw [sol_md_hybrid]
  have e1 : ∀ (F : M → S) (ρ : S × B → S), hybOut (mdC iv pad) (mdSim iv pad) D F ρ =
      (runH mdExt iv pad (fun (z : S) (_ : S) => z) F ρ
        (inlineC (fun m => (chainG mdExt (pad m) iv).map id) D) []).1 := by
    intro F ρ
    have h1 := inlineC_sim (mdC iv pad) (mdSim iv pad) ρ D []
    unfold hybOut
    erw [h1, hstep, hC]
    rfl
  have e2 : ∀ (F : M → S) (ρ : S × B → S), idealOut (mdSim iv pad) D F ρ =
      (runI mdExt iv pad (fun (z : S) (_ : S) => z) F ρ D []).1 := by
    intro F ρ
    unfold idealOut runI
    have : simH (mdSim iv pad) ρ = idealH mdExt iv pad (fun (z : S) (_ : S) => z) ρ := by
      funext st q
      cases q with
      | inl m => rfl
      | inr x =>
        show OComp.map _ ((mdSim iv pad).step ρ st x) = _
        rw [hstep]; rfl
    rw [this]; rfl
  refine le_trans (le_of_eq ?_) key |>.trans ?_
  · congr 2
    · congr 1; funext p; exact congrArg (fun b => b = true) (e1 p.1 p.2)
    · congr 1; funext p; exact congrArg (fun b => b = true) (e2 p.1 p.2)
  apply div_le_div_of_nonneg_right _ hS.le
  nlinarith [N.cast_nonneg (α := ℝ)]

end G
end Sol
end CityIndiff

open CityIndiff

theorem solution {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log q, ((mdSim iv pad).step ρ log q).depthLE 1) ∧
    ∀ (σ : ℕ) (D : Dist (S × B) S M S), D.costLE (mdCost pad) σ →
      advIndiff (mdC iv pad) (mdSim iv pad) D ≤ (σ * (σ + 1) : ℝ) / Fintype.card S :=
  CityIndiff.Sol.G.md_main iv pad hpf hne
