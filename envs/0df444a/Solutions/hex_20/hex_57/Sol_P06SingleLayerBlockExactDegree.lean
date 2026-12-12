-- Prove2me | solution 1 for P06SingleLayerBlockExactDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:17:37.117382+00:00
-- url     : https://prove2.me/submissions/c80dc1ae-e45b-4e36-9327-d4411f39e5e2

import Definitions.hex_95.hex_0e.Def_P06DoubleThreshold

section LowerProofSupport
variable {n k q m : Nat} {α : Type}
/- source: MultilinearTail -/

namespace TwoTail.Tail

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons : {n : Nat} → Bool → Bits n → Bits (n+1)

def wt {n : Nat} : Bits n → Nat
  | .nil => 0
  | .cons b bs => wt bs + (if b then 1 else 0)

def flip {n : Nat} : Bits n → Bits n
  | .nil => .nil
  | .cons b bs => .cons (!b) (flip bs)

inductive ML : Nat → Type
  | bit : Bool → ML 0
  | node : {n : Nat} → ML n → ML n → ML (n+1)

def ev {n : Nat} : ML n → Bits n → Bool
  | .bit b, .nil => b
  | .node p q, .cons b s => if b then xor (ev p s) (ev q s) else ev p s

def coeff {n : Nat} : ML n → Bits n → Bool
  | .bit b, .nil => b
  | .node p q, .cons b s => if b then coeff q s else coeff p s

theorem low_vanishing_implies_low_coeff_zero (p : ML n) (k : Nat)
    (hp : ∀ s, wt s < k → ev p s = false) :
    ∀ s, wt s < k → coeff p s = false := by
  induction p generalizing k with
  | bit b =>
    intro s hs
    cases s
    exact hp .nil hs
  | node p q ip iq =>
    intro s hs
    cases s with
    | cons b s =>
      cases b with
      | false =>
        change coeff p s = false
        refine ip k ?_ s ?_
        · intro t ht
          exact hp (.cons false t) (by simpa [wt] using ht)
        · simpa [wt] using hs
      | true =>
        change coeff q s = false
        refine iq (k-1) ?_ s ?_
        · intro t ht
          have lo : wt t < k := by omega
          have hi : wt t + 1 < k := by omega
          have h0 : ev p t = false := hp (.cons false t) (by simpa [wt] using lo)
          have h1 : xor (ev p t) (ev q t) = false :=
            hp (.cons true t) (by simpa [wt] using hi)
          rw [h0] at h1
          cases hq : ev q t <;> simp_all
        · simp [wt] at hs
          omega

def add {n : Nat} : ML n → ML n → ML n
  | .bit a, .bit b => .bit (xor a b)
  | .node p q, .node r s => .node (add p r) (add q s)

theorem ev_add (p q : ML n) (s : Bits n) :
    ev (add p q) s = xor (ev p s) (ev q s) := by
  induction p with
  | bit a =>
    cases q with
    | bit b =>
      cases s
      rfl
  | node p r ip ir =>
    cases q with
    | node q t =>
      cases s with
      | cons b s =>
        cases b with
        | false =>
          exact ip q s
        | true =>
          simp only [ev, add, if_true]
          rw [ip q s, ir t s]
          cases ev p s <;> cases ev r s <;> cases ev q s <;> cases ev t s <;> rfl

def refl {n : Nat} : ML n → ML n
  | .bit a => .bit a
  | .node p q =>
    let a := refl p
    let b := refl q
    .node (add a b) b

theorem ev_refl (p : ML n) (s : Bits n) : ev (refl p) s = ev p (flip s) := by
  induction p with
  | bit b =>
    cases s
    rfl
  | node p q ip iq =>
    cases s with
    | cons b s =>
      cases b with
      | false =>
        change ev (add (refl p) (refl q)) s = xor (ev p (flip s)) (ev q (flip s))
        rw [ev_add, ip, iq]
      | true =>
        change xor (ev (add (refl p) (refl q)) s) (ev (refl q) s) = ev p (flip s)
        rw [ev_add, ip, iq]
        cases ev p (flip s) <;> cases ev q (flip s) <;> rfl

theorem reflected_low_vanishing_implies_low_coeff_zero (p : ML n) (k : Nat)
    (hp : ∀ s, wt s < k → ev p (flip s) = false) :
    ∀ s, wt s < k → coeff (refl p) s = false := by
  apply low_vanishing_implies_low_coeff_zero (refl p) k
  intro s hs
  rw [ev_refl]
  exact hp s hs

end TwoTail.Tail
/- source: TailObstruction -/
namespace TwoTail.Tail

def up (f : Nat → Bool) (k : Nat) := f (k+1)
def gx (f g : Nat → Bool) (k : Nat) := xor (f k) (g k)
def grade {n : Nat} : ML n → (Nat → Bool) → Bool
  | .bit b, f => b && f 0
  | .node p q, f => xor (grade p f) (grade q (up f))

def sw : Nat → (Nat → Bool) → Bool
  | 0, f => f 0
  | k+1, f => xor (sw k f) (sw k (up f))

theorem grade_add (p q : ML n) (f : Nat → Bool) :
    grade (add p q) f = xor (grade p f) (grade q f) := by
  induction p generalizing f with
  | bit a =>
    cases q with
    | bit b => cases a <;> cases b <;> cases h : f 0 <;> simp [add, grade, h]
  | node p r ip ir =>
    cases q with
    | node q t =>
      simp only [add, grade]
      rw [ip q f, ir t (up f)]
      cases grade p f <;> cases grade r (up f) <;> cases grade q f <;> cases grade t (up f) <;> rfl

theorem grade_gx (p : ML n) (f g : Nat → Bool) :
    grade p (gx f g) = xor (grade p f) (grade p g) := by
  induction p generalizing f g with
  | bit a => cases a <;> cases f 0 <;> cases g 0 <;> rfl
  | node p q ip iq =>
    simp only [grade]
    change xor (grade p (gx f g)) (grade q (gx (up f) (up g))) = _
    rw [ip f g, iq (up f) (up g)]
    cases grade p f <;> cases grade q (up f) <;> cases grade p g <;> cases grade q (up g) <;> rfl

theorem grade_refl (p : ML n) (f : Nat → Bool) :
    grade (refl p) f = grade p (fun k => sw k f) := by
  induction p generalizing f with
  | bit a => rfl
  | node p q ip iq =>
    simp only [refl, grade, grade_add]
    rw [ip f, iq f, iq (up f)]
    have hf : up (fun k => sw k f) = gx (fun k => sw k f) (fun k => sw k (up f)) := rfl
    rw [hf, grade_gx]
    cases grade p (fun k => sw k f) <;> cases grade q (fun k => sw k f) <;>
      cases grade q (fun k => sw k (up f)) <;> rfl

theorem grade_ext (p : ML n) (f g : Nat → Bool)
    (hh : ∀ s, coeff p s = true → f (wt s) = g (wt s)) :
    grade p f = grade p g := by
  induction p generalizing f g with
  | bit a =>
    cases ha : a with
    | false => rfl
    | true =>
      have h : f 0 = g 0 := hh .nil (by simpa [coeff] using ha)
      simp [grade, h]
  | node p q ip iq =>
    simp only [grade]
    have hp : grade p f = grade p g := ip f g (by
      intro s hs
      exact hh (.cons false s) (by simpa [coeff] using hs))
    have hq : grade q (up f) = grade q (up g) := iq (up f) (up g) (by
      intro s hs
      exact hh (.cons true s) (by simpa [coeff] using hs))
    rw [hp,hq]

theorem coeff_add (p q : ML n) (s : Bits n) :
    coeff (add p q) s = xor (coeff p s) (coeff q s) := by
  induction p with
  | bit a =>
    cases q with
    | bit b => cases s; rfl
  | node p r ip ir =>
    cases q with
    | node q t =>
      cases s with
      | cons b s =>
        cases b
        · exact ip q s
        · exact ir t s

def const : (n : Nat) → Bool → ML n
  | 0, b => .bit b
  | n+1, b => .node (const n b) (const n false)

def zeros : (n : Nat) → Bits n
  | 0 => .nil
  | n+1 => .cons false (zeros n)

theorem wt_zeros (n : Nat) : wt (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zeros, wt] using ih

theorem ev_const (s : Bits n) (b : Bool) : ev (const n b) s = b := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih =>
    cases a
    · exact ih b
    · simp [const, ev, ih]

theorem coeff_const_of_positive (s : Bits n) (b : Bool) (h : 0 < wt s) :
    coeff (const n b) s = false := by
  induction s generalizing b with
  | nil => simp [wt] at h
  | cons a s ih =>
    cases a with
    | false => exact ih b (by simpa [wt] using h)
    | true =>
      change coeff (const _ false) s = false
      clear h ih
      induction s with
      | nil => rfl
      | cons a s ih => cases a <;> exact ih

theorem grade_zero (p : ML n) : grade p (fun _ => false) = false := by
  induction p with
  | bit a => cases a <;> rfl
  | node p q ip iq =>
    change xor (grade p (fun _ => false)) (grade q (fun _ => false)) = false
    rw [ip, iq]
    rfl

theorem grade_ones (p : ML n) :
    grade p (fun _ => true) = ev p (flip (zeros n)) := by
  induction p with
  | bit a => cases a <;> rfl
  | node p q ip iq =>
    change xor (grade p (fun _ => true)) (grade q (fun _ => true)) =
      xor (ev p (flip (zeros _))) (ev q (flip (zeros _)))
    rw [ip, iq]

theorem pascal_zero (n j : Nat) (h : n < j) : pascal n j = false := by
  induction n generalizing j with
  | zero => cases j <;> simp [pascal] <;> omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [pascal,ih j (by omega),ih (j+1) (by omega)]; rfl

theorem pascal_diag (n : Nat) : pascal n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal,ih,pascal_zero n (n+1) (by omega)]; rfl

theorem high_le (f : Nat → Bool) (N d : Nat)
    (h : ∀ i, i ≤ N → f i = true → i ≤ d) : high f N ≤ d := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    rw [high]; split
    · exact h _ (by omega) ‹_›
    · exact ih fun i hi => h i (by omega)

theorem below_high {f : Nat → Bool} {N i : Nat} (hi : i ≤ N) (h : f i = true) : i ≤ high f N := by
  induction N with
  | zero => exact hi
  | succ N ih =>
    rw [high]; split
    · exact hi
    · have : i ≠ N+1 := by intro he; subst i; contradiction
      exact ih (by omega)

theorem sw_add (k : Nat) (f g : Nat → Bool) : sw k (gx f g) = xor (sw k f) (sw k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    change xor (sw k (gx f g)) (sw k (gx (up f) (up g))) = xor (xor _ _) (xor _ _)
    rw [ih,ih]
    cases sw k f <;> cases sw k (up f) <;> cases sw k g <;> cases sw k (up g) <;> rfl

theorem sw_diff (k : Nat) (f : Nat → Bool) : sw k (gx f (up f)) = sw (k+1) f := sw_add k _ _

theorem sw_agree (k : Nat) (f g : Nat → Bool) (h : ∀ i, i ≤ k → f i = g i) : sw k f = sw k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by omega)
  | succ k ih =>
    rw [sw,sw,ih f g (fun i hi => h i (by omega)),ih (up f) (up g) (fun i hi => h (i+1) (by omega))]

/-- An explicit dual: coefficient i is (t-i choose A) mod 2 on the reversed interval. -/
def dual (t A : Nat) (i : Nat) : Bool := if i ≤ t then pascal (t-i) A else false

theorem dual_vanish (t A k : Nat) (lo : A < k) (hi : k ≤ t) : sw k (dual t A) = false := by
  induction A generalizing k t with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [sw,sw_agree k (dual t 0) (up (dual t 0)) (by
        intro i h
        have z (u : Nat) : pascal u 0 = true := by cases u <;> rfl
        simp [up,dual,show i ≤ t from by omega,show i+1 ≤ t from by omega,z])]
      simp
  | succ A ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [← sw_diff,sw_agree k _ (dual (t-1) A) (by
        intro i h
        simp only [gx,up,dual,show i ≤ t from by omega,show i+1 ≤ t from by omega,
          show i ≤ t-1 from by omega,↓reduceIte]
        rw [show t-i = (t-1-i)+1 from by omega, show t-(i+1) = t-1-i from by omega,pascal]
        cases pascal (t-1-i) A <;> cases pascal (t-1-i) (A+1) <;> rfl)]
      exact ih _ _ (by omega) (by omega)

theorem grade_const (n : Nat) (b : Bool) (f : Nat → Bool) : grade (const n b) f = (b && f 0) := by
  induction n generalizing b f with
  | zero => rfl
  | succ n ih => simp [const,grade,ih]

theorem tail_bound (p : ML n) (A B d : Nat) (ha : 0 < A)
    (lo : ∀ s, wt s < A → ev p s = false)
    (hi : ∀ s, wt s < B → ev p (flip s) = true)
    (deg : ∀ s, d < wt s → coeff p s = false) : optimum A B ≤ d := by
  apply high_le
  intro j hj hco
  by_cases ok : j ≤ d
  · exact ok
  cases j with
  | zero => omega
  | succ t =>
    cases A with
    | zero => omega
    | succ a =>
      change pascal t a = true at hco
      let f := dual t a
      have cl := low_vanishing_implies_low_coeff_zero p (a+1) lo
      have hr : ∀ s, wt s < B → coeff (add (refl p) (const n true)) s = false := by
        apply low_vanishing_implies_low_coeff_zero
        intro s hs
        rw [ev_add,ev_refl,hi s hs,ev_const]; rfl
      have hz : grade (add (refl p) (const n true)) f = false := by
        rw [grade_ext _ f (fun _ => false) (by
          intro s hs
          by_cases h : wt s < B
          · rw [hr s h] at hs; contradiction
          · unfold f dual
            split
            · exact pascal_zero _ _ (by omega)
            · rfl), grade_zero]
      have hx : grade p (fun k => sw k f) = false := by
        rw [grade_ext _ _ (fun _ => false) (by
          intro s hs
          by_cases h : wt s < a+1
          · rw [cl s h] at hs; contradiction
          by_cases ht : d < wt s
          · rw [deg s ht] at hs; contradiction
          exact dual_vanish t a _ (by omega) (by omega)),grade_zero]
      rw [grade_add,grade_refl,hx,grade_const] at hz
      simp [f,dual,hco] at hz

end TwoTail.Tail
/- source: TriSupport -/

namespace TwoTail.Tail
inductive Tri : Nat → Type
  | nil : Tri 0
  | cons : {n : Nat} → Option Bool → Tri n → Tri (n+1)

def td {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => td t + if o.isSome then 1 else 0

def tl {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => tl t + if o == some true then 1 else 0

def tr {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => tr t + if o == some false then 1 else 0

def tval {n : Nat} : Tri n → Bits n → Bool
  | .nil, .nil => true
  | .cons o t, .cons b s => (match o with
    | none => true
    | some q => q == b) && tval t s

def embed {n : Nat} : Tri n → ML n
  | .nil => .bit true
  | @Tri.cons n o t =>
    let p := embed t
    match o with
    | none => .node p (const n false)
    | some true => .node (const n false) p
    | some false => .node p p

theorem coeff_const_false (s : Bits n) : coeff (const n false) s = false := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> exact ih

theorem ev_embed (t : Tri n) (s : Bits n) : ev (embed t) s = tval t s := by
  induction t with
  | nil => cases s; rfl
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none => cases b <;> simp [embed, ev, tval, ev_const, ih]
      | some o => cases o <;> cases b <;> simp [embed, ev, tval, ev_const, ih]

theorem embed_bound (t : Tri n) (s : Bits n) (h : td t < wt s) :
    coeff (embed t) s = false := by
  induction t with
  | nil => cases s; simp [td, wt] at h
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b with
        | false => exact ih s (by simpa [td, wt] using h)
        | true => exact coeff_const_false s
      | some o =>
        cases o <;> cases b
        · apply ih s
          simp [td, wt] at h
          omega
        · exact ih s (by simpa [td, wt] using h)
        · exact coeff_const_false s
        · exact ih s (by simpa [td, wt] using h)

theorem support_left (t : Tri n) (s : Bits n) (h : tval t s = true) :
    tl t ≤ wt s := by
  induction t with
  | nil => cases s; simp [tl, wt]
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b <;> simp [tl, wt, tval] at h ⊢
        · exact ih s h
        · have := ih s h; omega
      | some o =>
        cases o <;> cases b <;> simp [tl, wt, tval] at h ⊢
        · exact ih s h
        · exact ih s h

theorem support_right (t : Tri n) (s : Bits n) (h : tval t (flip s) = true) :
    tr t ≤ wt s := by
  induction t with
  | nil => cases s; simp [tr, wt]
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b <;> simp [tr, wt, tval, flip] at h ⊢
        · exact ih s h
        · have := ih s h; omega
      | some o =>
        cases o <;> cases b <;> simp [tr, wt, tval, flip] at h ⊢
        · exact ih s h
        · exact ih s h

def tsum : List (Tri n) → ML n
  | [] => const n false
  | t::ts => add (embed t) (tsum ts)

theorem tsum_degree (l : List (Tri n)) (d : Nat)
    (h : ∀ t ∈ l, td t ≤ d) :
    ∀ s, d < wt s → coeff (tsum l) s = false := by
  induction l with
  | nil =>
    intro s _
    exact coeff_const_false s
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, td u ≤ d := fun u hu => h u (by simp [hu])
    simp [tsum, coeff_add, embed_bound t s (by omega : td t < wt s), ih hl s hs]

theorem tsum_low_left (A : Nat) (l : List (Tri n)) (h : ∀ t ∈ l, A ≤ tl t) :
    ∀ s, wt s < A → ev (tsum l) s = false := by
  induction l with
  | nil => intro s _; exact ev_const s false
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, A ≤ tl u := fun u hu => h u (by simp [hu])
    have hz : tval t s = false := by
      cases he : tval t s
      · rfl
      · have := support_left t s he
        omega
    simp [tsum, ev_add, ev_embed, hz, ih hl s hs]

theorem tsum_low_right (B : Nat) (l : List (Tri n)) (h : ∀ t ∈ l, B ≤ tr t) :
    ∀ s, wt s < B → ev (tsum l) (flip s) = false := by
  induction l with
  | nil => intro s _; exact ev_const (flip s) false
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, B ≤ tr u := fun u hu => h u (by simp [hu])
    have hz : tval t (flip s) = false := by
      cases he : tval t (flip s)
      · rfl
      · have := support_right t s he
        omega
    simp [tsum, ev_add, ev_embed, hz, ih hl s hs]

theorem quotient_bound (A B : Nat) (ha : 0 < A) (l r : List (Tri n)) (d : Nat)
    (lh : ∀ t ∈ l, A ≤ tl t) (rh : ∀ t ∈ r, B ≤ tr t)
    (ld : ∀ t ∈ l, td t ≤ d)
    (h : ∀ s, xor (ev (tsum l) s) (ev (tsum r) s) = true) : optimum A B ≤ d := by
  apply tail_bound (tsum l) A B d ha
  · exact tsum_low_left A l lh
  · intro s hs
    have hh := h (flip s)
    rw [tsum_low_right B r rh s hs] at hh
    simpa using hh
  · exact tsum_degree l d ld

end TwoTail.Tail
/- source: TriInterpolation -/
namespace TwoTail.Tail

inductive TP : Nat → Type
  | bit : Bool → TP 0
  | node : {n : Nat} → TP n → TP n → TP n → TP (n+1)

def tev {n : Nat} : TP n → Tri n → Bool
  | .bit b, .nil => b
  | .node p l r, .cons side s =>
    match side with
    | none => tev p s
    | some true => xor (tev p s) (tev l s)
    | some false => xor (tev p s) (tev r s)

def tcoeff {n : Nat} : TP n → Tri n → Bool
  | .bit b, .nil => b
  | .node p l r, .cons side s =>
    match side with
    | none => tcoeff p s
    | some true => tcoeff l s
    | some false => tcoeff r s

theorem low_rectangle_coefficients (p : TP n) (a b : Nat)
    (h : ∀ s, tl s < a → tr s < b → tev p s = false) :
    ∀ s, tl s < a → tr s < b → tcoeff p s = false := by
  induction p generalizing a b with
  | bit c =>
    intro s ha hb
    cases s
    exact h .nil ha hb
  | node p l r ihp ihl ihr =>
    intro s ha hb
    cases s with
    | cons o s =>
      cases o with
      | none =>
        change tcoeff p s = false
        refine ihp a b ?_ s ?_ ?_
        · intro u hl hr
          exact h (.cons none u) (by simpa [tl] using hl) (by simpa [tr] using hr)
        · simpa [tl] using ha
        · simpa [tr] using hb
      | some o =>
        cases o with
        | false =>
          change tcoeff r s = false
          refine ihr a (b-1) ?_ s ?_ ?_
          · intro u hl hr
            have hr0 : tr u < b := by omega
            have hr1 : tr u + 1 < b := by omega
            have h0 : tev p u = false :=
              h (.cons none u) (by simpa [tl] using hl) (by simpa [tr] using hr0)
            have h1 : xor (tev p u) (tev r u) = false :=
              h (.cons (some false) u) (by simpa [tl] using hl) (by simpa [tr] using hr1)
            rw [h0] at h1
            cases hR : tev r u <;> simp_all
          · simpa [tl] using ha
          · simp [tr] at hb
            omega
        | true =>
          change tcoeff l s = false
          refine ihl (a-1) b ?_ s ?_ ?_
          · intro u hl hr
            have hl0 : tl u < a := by omega
            have hl1 : tl u + 1 < a := by omega
            have h0 : tev p u = false :=
              h (.cons none u) (by simpa [tl] using hl0) (by simpa [tr] using hr)
            have h1 : xor (tev p u) (tev l u) = false :=
              h (.cons (some true) u) (by simpa [tl] using hl1) (by simpa [tr] using hr)
            rw [h0] at h1
            cases hL : tev l u <;> simp_all
          · simp [tl] at ha
            omega
          · simpa [tr] using hb

def terms {n : Nat} : TP n → List (Tri n)
  | .bit b => if b then [.nil] else []
  | .node p l r => (terms p).map (Tri.cons none) ++
      ((terms l).map (Tri.cons (some true)) ++ (terms r).map (Tri.cons (some false)))

theorem terms_mem_iff_coeff (p : TP n) (s : Tri n) :
    s ∈ terms p ↔ tcoeff p s = true := by
  induction p with
  | bit b =>
    cases s
    cases b <;> simp [terms,tcoeff]
  | node p l r ihp ihl ihr =>
    cases s with
    | cons o s =>
      cases o with
      | none => simp [terms,tcoeff,ihp]
      | some b =>
        cases b <;> simp [terms,tcoeff,ihl,ihr]

def cross {n : Nat} : Bits n → Tri n
  | .nil => .nil
  | .cons b s => .cons (some b) (cross s)

def tlist : List (Tri n) → Bits n → Bool
  | [], _ => false
  | t::ts, s => xor (tval t s) (tlist ts s)

theorem tlist_tsum (l : List (Tri n)) (s : Bits n) :
    tlist l s = ev (tsum l) s := by
  induction l with
  | nil => exact (ev_const s false).symm
  | cons t l ih => simp [tsum,tlist,ev_add,ev_embed,ih]

theorem tlist_append (l r : List (Tri n)) (s : Bits n) :
    tlist (l++r) s = xor (tlist l s) (tlist r s) := by
  induction l with
  | nil => cases h : tlist r s <;> simp [tlist,h]
  | cons t l ih =>
    simp only [List.cons_append,tlist]
    rw [ih]
    cases tval t s <;> cases tlist l s <;> cases tlist r s <;> rfl

theorem tlist_map (l : List (Tri n)) (s : Bits n) (o : Option Bool) (b : Bool) :
    tlist (l.map (Tri.cons o)) (.cons b s) =
      ((match o with | none => true | some q => q == b) && tlist l s) := by
  induction l with
  | nil => cases o <;> simp [tlist]
  | cons t l ih =>
    simp only [List.map_cons,tlist]
    rw [ih]
    cases o with
    | none => simp [tval]
    | some q => cases q <;> cases b <;> simp [tval]

theorem tlist_terms (p : TP n) (s : Bits n) : tlist (terms p) s = tev p (cross s) := by
  induction p with
  | bit b => cases s; cases b <;> rfl
  | node p l r hp hl hr =>
    cases s with
    | cons b s =>
      cases b <;> simp [terms,tlist_append,tlist_map, hp,hl,hr,tev,cross]

def leftEnough (A : Nat) (t : Tri n) : Bool := decide (A ≤ tl t)

theorem tlist_partition (A : Nat) (l : List (Tri n)) (s : Bits n) :
    tlist l s = xor (tlist (l.filter (leftEnough A)) s)
      (tlist (l.filter (fun t => !leftEnough A t)) s) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    cases ht : leftEnough A t <;> simp only [List.filter_cons, ht, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, tlist] <;>
      rw [ih] <;> cases tval t s <;> cases tlist (l.filter (leftEnough A)) s <;>
      cases tlist (l.filter (fun t => !leftEnough A t)) s <;> rfl

theorem degree_from_clear_top (A B : Nat) (ha : 0 < A) (p : TP n) (d : Nat)
    (low : ∀ s, tl s < A → tr s < B → tev p s = false)
    (slice : ∀ s, tev p (cross s) = true)
    (bd : ∀ s, tcoeff p s = true → td s ≤ d) : optimum A B ≤ d := by
  apply quotient_bound A B ha (terms p |>.filter (leftEnough A))
    (terms p |>.filter (fun t => !leftEnough A t)) d
  · intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  · intro t ht
    have hm := List.mem_filter.mp ht
    have hco := (terms_mem_iff_coeff p t).mp hm.1
    have hl : tl t < A := by
      have hF : leftEnough A t = false := by cases h : leftEnough A t <;> simp_all
      exact Nat.lt_of_not_ge (of_decide_eq_false hF)
    by_cases hr : tr t < B
    · rw [low_rectangle_coefficients p A B low t hl hr] at hco
      contradiction
    · omega
  · intro t ht
    exact bd t ((terms_mem_iff_coeff p t).mp (List.mem_filter.mp ht).1)
  · intro s
    rw [← tlist_tsum, ← tlist_tsum, ← tlist_partition A, tlist_terms]
    exact slice s

end TwoTail.Tail
/- source: TriSubstitution -/
namespace TwoTail.Tail

def compat (a b : Option Bool) : Option (Option Bool) :=
  match a, b with
  | none, b => some b
  | a, none => some a
  | some a, some b => if a == b then some (some a) else none

def join {n : Nat} : Tri n → Tri n → Option (Tri n)
  | .nil, .nil => some .nil
  | .cons a x, .cons b y =>
    match compat a b, join x y with
    | some c, some z => some (.cons c z)
    | _, _ => none

theorem compat_degree (a b c : Option Bool) (h : compat a b = some c) :
    (if c.isSome then 1 else 0 : Nat) ≤
    (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0) := by
  cases a with
  | none => cases b <;> cases h <;> simp
  | some a =>
    cases b with
    | none => cases h; simp
    | some b => cases a <;> cases b <;> simp [compat] at h <;> simp_all

theorem join_bound (a b c : Tri n) (h : join a b = some c) :
    td c ≤ td a + td b := by
  induction a with
  | nil =>
    cases b
    cases c
    decide
  | cons a x ih =>
    cases b with
    | cons b y =>
      simp only [join] at h
      cases hc : compat a b with
      | none => simp [hc] at h
      | some q =>
        cases hz : join x y with
        | none => simp [hc,hz] at h
        | some z =>
          simp [hc,hz] at h
          subst c
          have h1 := compat_degree a b q hc
          have h2 := ih y z hz
          simp only [td]
          omega

def mulTri (p q : List (Tri n)) : List (Tri n) :=
  p.flatMap (fun a => q.filterMap (join a))

theorem mulTri_bound (p q : List (Tri n)) (a b : Nat)
    (hp : ∀ t ∈ p, td t ≤ a) (hq : ∀ t ∈ q, td t ≤ b) :
    ∀ t ∈ mulTri p q, td t ≤ a+b := by
  intro t ht
  simp only [mulTri,List.mem_flatMap,List.mem_filterMap] at ht
  obtain ⟨x,hx,y,hy,he⟩ := ht
  have w := join_bound x y t he
  exact Nat.le_trans w (Nat.add_le_add (hp x hx) (hq y hy))

def oneTri : (n : Nat) → Tri n
  | 0 => .nil
  | n+1 => .cons none (oneTri n)

theorem td_oneTri (n : Nat) : td (oneTri n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [oneTri,td] using ih

def prodTri (p : List (List (Tri n))) : List (Tri n) :=
  p.foldr mulTri [oneTri n]

theorem prodTri_bound (p : List (List (Tri n))) (k : Nat)
    (h : ∀ q ∈ p, ∀ t ∈ q, td t ≤ k) :
    ∀ t ∈ prodTri p, td t ≤ k*p.length := by
  induction p with
  | nil =>
    intro t ht
    have he : t = oneTri n := by simpa [prodTri] using ht
    subst t
    simp [td_oneTri]
  | cons q p ih =>
    intro t ht
    have hq : ∀ u ∈ q, td u ≤ k := fun u hu => h q (by simp) u hu
    have hr : ∀ u ∈ prodTri p, td u ≤ k*p.length := ih (fun w hw => h w (by simp [hw]))
    have ht2 : t ∈ mulTri q (prodTri p) := by simpa [prodTri] using ht
    have hd := mulTri_bound q (prodTri p) k (k*p.length) hq hr t ht2
    simpa [Nat.mul_succ,Nat.mul_add,Nat.add_comm] using hd

def substTri (p : List (List (List (Tri n)))) : List (Tri n) :=
  p.flatMap prodTri

theorem substTri_bound (p : List (List (List (Tri n)))) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ q ∈ p, ∀ r ∈ q, ∀ t ∈ r, td t ≤ k) :
    ∀ t ∈ substTri p, td t ≤ k*d := by
  intro t ht
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp ht
  exact Nat.le_trans (prodTri_bound q k (hk q hq) t h) (Nat.mul_le_mul_left k (hd q hq))

end TwoTail.Tail
/- source: TriBridge -/
namespace TwoTail.Tail

def tz : (n : Nat) → TP n
  | 0 => .bit false
  | n+1 => .node (tz n) (tz n) (tz n)

def tadd {n : Nat} : TP n → TP n → TP n
  | .bit x, .bit y => .bit (xor x y)
  | .node p l r, .node q a b => .node (tadd p q) (tadd l a) (tadd r b)

def pureTri {n : Nat} : Tri n → TP n
  | .nil => .bit true
  | @Tri.cons n o t =>
    let p := pureTri t
    match o with
    | none => .node p (tz n) (tz n)
    | some true => .node (tz n) p (tz n)
    | some false => .node (tz n) (tz n) p

def fromTerms (l : List (Tri n)) : TP n := l.foldr (fun t r => tadd (pureTri t) r) (tz n)

theorem coeff_tz (s : Tri n) : tcoeff (tz n) s = false := by
  induction s with
  | nil => rfl
  | cons o s ih => cases o with
    | none => exact ih
    | some o => cases o <;> exact ih

theorem coeff_tadd (p q : TP n) (s : Tri n) :
    tcoeff (tadd p q) s = xor (tcoeff p s) (tcoeff q s) := by
  induction p with
  | bit a => cases q; cases s; rfl
  | node p l r ip il ir =>
    cases q with
    | node q u v =>
      cases s with
      | cons o s =>
        cases o with
        | none => exact ip q s
        | some o =>
          cases o with
          | false => exact ir v s
          | true => exact il u s

theorem coeff_pure (p q : Tri n) : tcoeff (pureTri p) q = true ↔ p = q := by
  induction p with
  | nil => cases q; simp [pureTri,tcoeff]
  | cons b p ih =>
    cases q with
    | cons c q =>
      cases b with
      | none =>
        cases c with
        | none => simpa [pureTri,tcoeff] using ih q
        | some c => cases c <;> simp [pureTri,tcoeff,coeff_tz]
      | some b =>
        cases c with
        | none => cases b <;> simp [pureTri,tcoeff,coeff_tz]
        | some c =>
          cases b <;> cases c <;> simp [pureTri,tcoeff,coeff_tz,ih]

theorem coeff_true_mem (l : List (Tri n)) (q : Tri n)
    (h : tcoeff (fromTerms l) q = true) : q ∈ l := by
  induction l with
  | nil => simp [fromTerms,coeff_tz] at h
  | cons p l ih =>
    change tcoeff (tadd (pureTri p) (fromTerms l)) q = true at h
    rw [coeff_tadd] at h
    by_cases hp : tcoeff (pureTri p) q = true
    · rw [← (coeff_pure p q).mp hp]
      simp
    · have h0 : tcoeff (pureTri p) q = false := by cases g : tcoeff (pureTri p) q <;> simp_all
      have hq : tcoeff (fromTerms l) q = true := by simpa [h0] using h
      simp [ih hq]

theorem bounded_source_clear_top (A B : Nat) (ha : 0 < A) (p : List (List (List (Tri n)))) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ q ∈ p, ∀ r ∈ q, ∀ t ∈ r, td t ≤ k)
    (low : ∀ s, tl s < A → tr s < B → tev (fromTerms (oneTri n :: substTri p)) s = false)
    (slice : ∀ s, tev (fromTerms (oneTri n :: substTri p)) (cross s) = true) : optimum A B ≤ k*d := by
  apply degree_from_clear_top A B ha (fromTerms (oneTri n :: substTri p)) (k*d) low slice
  intro s hs
  have hm := coeff_true_mem (oneTri n :: substTri p) s hs
  rcases List.mem_cons.mp hm with h0 | h1
  · subst s
    simp [td_oneTri]
  · exact substTri_bound p d k hd hk s h1

end TwoTail.Tail
/- source: TriEval -/
namespace TwoTail.Tail

def selectAt (a b : Option Bool) : Bool :=
  match a with
  | none => true
  | some q => b == some q

def mv {n : Nat} : Tri n → Tri n → Bool
  | .nil, .nil => true
  | .cons a m, .cons b s => selectAt a b && mv m s

def jv (m : Option (Tri n)) (s : Tri n) : Bool :=
  match m with | none => false | some t => mv t s

theorem tev_tz (s : Tri n) : tev (tz n) s = false := by
  induction s with
  | nil => rfl
  | cons o s ih =>
    cases o with
    | none => exact ih
    | some b => cases b <;> simp [tz,tev,ih]

theorem tev_tadd (p q : TP n) (s : Tri n) :
    tev (tadd p q) s = xor (tev p s) (tev q s) := by
  induction p with
  | bit a => cases q; cases s; rfl
  | node p l r ip il ir =>
    cases q with
    | node q u v =>
      cases s with
      | cons o s =>
        cases o with
        | none => exact ip q s
        | some b =>
          cases b
          · simp only [tadd,tev]
            rw [ip q s, ir v s]
            cases tev p s <;> cases tev r s <;> cases tev q s <;> cases tev v s <;> rfl
          · simp only [tadd,tev]
            rw [ip q s, il u s]
            cases tev p s <;> cases tev l s <;> cases tev q s <;> cases tev u s <;> rfl

theorem tev_pure (m s : Tri n) : tev (pureTri m) s = mv m s := by
  induction m with
  | nil => cases s; rfl
  | cons o m ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b with
        | none => simpa [pureTri,tev,mv,selectAt] using ih s
        | some b => cases b <;> simp [pureTri,tev,mv,selectAt,ih,tev_tz]
      | some o =>
        cases b with
        | none => cases o <;> simp [pureTri,tev,mv,selectAt,tev_tz]
        | some b => cases o <;> cases b <;> simp [pureTri,tev,mv,selectAt,ih,tev_tz]

theorem compat_sem (a b c : Option Bool) :
    (match compat a b with | none => false | some x => selectAt x c) =
      (selectAt a c && selectAt b c) := by
  cases a with
  | none => simp [selectAt,compat]
  | some a =>
    cases b with
    | none => simp [selectAt,compat]
    | some b =>
      cases c with
      | none => cases a <;> cases b <;> rfl
      | some c => cases a <;> cases b <;> cases c <;> rfl

theorem join_sem (m n s : Tri k) :
    jv (join m n) s = (mv m s && mv n s) := by
  induction m with
  | nil => cases n; cases s; rfl
  | cons a m ih =>
    cases n with
    | cons b n =>
      cases s with
      | cons c s =>
        have he := compat_sem a b c
        have ht := ih n s
        cases h1 : compat a b with
        | none =>
          simp [h1] at he
          simp [join,h1,jv,mv]
          intro ha hm hb
          have z := he ha
          simp_all
        | some u =>
          cases h2 : join m n with
          | none =>
            simp [jv,h2] at ht
            simp [join,h1,h2,jv,mv]
            intro ha hm hb
            exact ht hm
          | some v =>
            simp [jv,h2] at ht
            simp [h1] at he
            simp [join,h1,h2,jv,mv,he,ht]
            cases selectAt a c <;> cases selectAt b c <;>
              cases mv m s <;> cases mv n s <;> rfl

def pv (l : List (Tri n)) (s : Tri n) : Bool :=
  l.foldr (fun t b => xor (mv t s) b) false

theorem pv_fromTerms (l : List (Tri n)) (s : Tri n) :
    pv l s = tev (fromTerms l) s := by
  induction l with
  | nil => exact (tev_tz s).symm
  | cons t l ih =>
    change xor (mv t s) (pv l s) = tev (tadd (pureTri t) (fromTerms l)) s
    rw [tev_tadd,tev_pure,ih]

theorem pv_append (l r : List (Tri n)) (s : Tri n) :
    pv (l++r) s = xor (pv l s) (pv r s) := by
  induction l with
  | nil => cases hh : pv r s <;> simp [pv] at * <;> simp_all
  | cons t l ih =>
    change xor (mv t s) (pv (l++r) s) = xor (xor (mv t s) (pv l s)) (pv r s)
    rw [ih]
    cases mv t s <;> cases pv l s <;> cases pv r s <;> rfl

theorem pv_filterMap_join (m : Tri n) (l : List (Tri n)) (s : Tri n) :
    pv (l.filterMap (join m)) s = (mv m s && pv l s) := by
  induction l with
  | nil => cases h : mv m s <;> rfl
  | cons t l ih =>
    have hs := join_sem m t s
    cases h : join m t with
    | none =>
      have hz : (mv m s && mv t s) = false := by simpa [h,jv] using hs.symm
      simp [h,ih]
      change _ = (mv m s && xor (mv t s) (pv l s))
      cases h1 : mv m s <;> cases h2 : mv t s <;> simp_all
    | some u =>
      have hu : mv u s = (mv m s && mv t s) := by simpa [h,jv] using hs
      simp only [List.filterMap_cons,h]
      change xor (mv u s) (pv (List.filterMap (join m) l) s) = (mv m s && xor (mv t s) (pv l s))
      rw [ih,hu]
      cases mv m s <;> cases mv t s <;> cases pv l s <;> rfl

theorem pv_mulTri (p q : List (Tri n)) (s : Tri n) :
    pv (mulTri p q) s = (pv p s && pv q s) := by
  induction p with
  | nil => cases h : pv q s <;> rfl
  | cons t p ih =>
    simp only [mulTri,List.flatMap_cons]
    rw [pv_append,pv_filterMap_join]
    change xor (mv t s && pv q s) (pv (mulTri p q) s) = (xor (mv t s) (pv p s) && pv q s)
    rw [ih]
    cases mv t s <;> cases pv p s <;> cases pv q s <;> rfl

end TwoTail.Tail
/- source: SourceLower -/
namespace TwoTail.Tail

theorem mv_one (s : Tri n) : mv (oneTri n) s = true := by
  induction s with
  | nil => rfl
  | cons o s ih => simp [mv,oneTri,selectAt,ih]

def boolProd (l : List Bool) := l.foldr (· && ·) true
def boolSum (l : List Bool) := l.foldr xor false

theorem pv_prodTri (p : List (List (Tri n))) (s : Tri n) :
    pv (prodTri p) s = boolProd (p.map (fun q => pv q s)) := by
  induction p with
  | nil => simp [pv,prodTri,boolProd,mv_one]
  | cons q p ih =>
    change pv (mulTri q (prodTri p)) s = (pv q s && boolProd (List.map (fun q => pv q s) p))
    rw [pv_mulTri,ih]

theorem pv_substTri (p : List (List (List (Tri n)))) (s : Tri n) :
    pv (substTri p) s = boolSum (p.map (fun l => boolProd (l.map (fun q => pv q s)))) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change pv (prodTri q ++ substTri p) s = xor (boolProd (List.map (fun q => pv q s) q)) _
    rw [pv_append,pv_prodTri,ih]
    rfl

def evalSrc (p : List (List α)) (e : α → Bool) : Bool :=
  boolSum (p.map (fun q => boolProd (q.map e)))

theorem interpreted_clear_source (p : List (List α)) (im : α → List (Tri n)) (s : Tri n) :
    tev (fromTerms (oneTri n :: substTri (p.map fun q => q.map im))) s =
    xor true (evalSrc p (fun j => pv (im j) s)) := by
  rw [← pv_fromTerms]
  change xor (mv (oneTri n) s) (pv (substTri (p.map fun q => q.map im)) s) = _
  rw [mv_one,pv_substTri]
  simp [evalSrc,List.map_map,Function.comp_def]

theorem abstract_ordinary_source_lower (A B : Nat) (ha : 0 < A)
    (p : List (List α)) (im : α → List (Tri n))
    (strong : Tri n → α → Bool) (weak : Bits n → α → Bool) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ j, ∀ t ∈ im j, td t ≤ k)
    (strong_identity : ∀ s, evalSrc p (strong s) = true)
    (weak_identity : ∀ s, evalSrc p (weak s) = false)
    (agrees_low : ∀ s, tl s < A → tr s < B → ∀ j, pv (im j) s = strong s j)
    (agrees_cross : ∀ s j, pv (im j) (cross s) = weak s j) : optimum A B ≤ k*d := by
  apply bounded_source_clear_top A B ha (p.map fun q => q.map im) d k
  · intro q hq
    rcases List.mem_map.mp hq with ⟨r,hr,he⟩
    subst q
    simpa using hd r hr
  · intro q hq r hr t ht
    rcases List.mem_map.mp hq with ⟨u,hu,he⟩
    subst q
    rcases List.mem_map.mp hr with ⟨j,hj,hi⟩
    subst r
    exact hk j t ht
  · intro s hl hr
    rw [interpreted_clear_source,funext (agrees_low s hl hr),strong_identity]
    rfl
  · intro s
    rw [interpreted_clear_source,funext (agrees_cross s),weak_identity]
    rfl

end TwoTail.Tail
/- source: RealLower -/
namespace TwoTail.Tail

def litAt {n : Nat} : Fin n → Bool → Tri n
  | ⟨i,h⟩, b =>
    match n with
    | 0 => False.elim (Nat.not_lt_zero _ h)
    | k+1 => if hi : i = 0 then .cons (some b) (oneTri k)
      else .cons none (litAt ⟨i-1, by omega⟩ b)

def readAt (i : Fin n) (b : Bool) (s : Tri n) : Bool := mv (litAt i b) s

theorem litAt_td (i : Fin n) (b : Bool) : td (litAt i b) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    by_cases h : i = 0
    · simp [litAt,h,td,td_oneTri]
    · simp [litAt,h,td,ih]

theorem readAt_exclusive (i : Fin n) (s : Tri n) :
    (readAt i true s && readAt i false s) = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    cases s with
    | cons a t =>
      by_cases h : i = 0
      · cases a with
        | none => simp [readAt,litAt,h,mv,selectAt]
        | some b => cases b <;> simp [readAt,litAt,h,mv,selectAt]
      · simpa [readAt,litAt,h,mv,selectAt] using ih ⟨i-1,by omega⟩ t

theorem readAt_cross (i : Fin n) (s : Bits n) :
    readAt i true (cross s) = !readAt i false (cross s) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    cases s with
    | cons a t =>
      by_cases h : i = 0
      · cases a <;> simp [readAt,litAt,h,cross,mv,selectAt,mv_one]
      · simpa [readAt,litAt,h,cross,mv,selectAt] using ih ⟨i-1,by omega⟩ t

def xor00Value (i : Fin n) (s : Tri n) : Bool :=
  !readAt i true s && !readAt i false s

def xor11Value (i : Fin n) (s : Tri n) : Bool :=
  readAt i true s && readAt i false s

def noneRep (i : Fin n) : List (Tri n) := [oneTri n,litAt i true,litAt i false]

theorem noneRep_sound (i : Fin n) (s : Tri n) : pv (noneRep i) s = xor00Value i s := by
  have hh := readAt_exclusive i s
  simp only [noneRep,pv,List.foldr_cons,List.foldr_nil,mv_one, xor00Value,readAt] at *
  revert hh
  cases mv (litAt i true) s <;> cases mv (litAt i false) s <;> decide

theorem noneRep_bound (i : Fin n) : ∀ t ∈ noneRep i, td t ≤ 1 := by
  intro t h
  simp [noneRep] at h
  rcases h with h|h|h <;> subst t <;> simp [td_oneTri,litAt_td]


end TwoTail.Tail
end LowerProofSupport

namespace TwoTail.Tail
open Gates Template
variable {c : Code} {R : Type} {n : Nat}

def readBase (s : Tri c.n) : Base c → Bool
  | (.inl i,b) => readAt i b s
  | (.inr _,_) => false

def readLit (s : Tri c.n) (x : Lit c) : Bool := if x.2 then !readBase s x.1 else readBase s x.1

def input (s : Tri c.n) : Env c Bool
  | .inl v => readBase s v
  | .inr b => boolProd (b.val.map (readLit s))

theorem lit_in (s : Tri c.n) (x : Lit c) : lit booleanF2 (input s) x = readLit s x := by
  simp only [lit,readLit,booleanF2,input]; split <;> simp

theorem gate_in (s : Tri c.n) (b : Block c) :
    input s (.inr b) = term b.val Bool booleanF2 (input s) := by
  have h : lit booleanF2 (input s) = readLit (c:=c) s := funext (lit_in s)
  unfold term evMono
  rw [h]; rfl

theorem term_cat (w v : Word c) (o : F2Ops R) (e : Env c R) :
    term (w++v) R o e = o.m (term w R o e) (term v R o e) := by
  induction w with
  | nil => exact (o.mu _).symm
  | cons i w ih =>
    change o.m (lit o e i) (term (w++v) R o e) = o.m (o.m (lit o e i) (term w R o e)) _
    rw [ih,o.ma]

theorem wire_in (s : Tri c.n) (bs : List (Block c)) :
    wire bs Bool booleanF2 (input s) = term (joinBlocks bs) Bool booleanF2 (input s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (input s (.inr b) && wire bs Bool booleanF2 (input s)) =
      term (b.val ++ joinBlocks bs) Bool booleanF2 (input s)
    rw [ih,gate_in,term_cat]; rfl

theorem count_side (s : Tri n) (b : Bool) :
    ((List.finRange n).filter fun i => readAt i b s).length = if b then tl s else tr s := by
  induction s with
  | nil => cases b <;> rfl
  | @cons k a s ih =>
    have shift (i : Fin k) : readAt i.succ b (.cons a s) = readAt i b s := by
      rcases i with ⟨i,h⟩
      simp [readAt,Fin.succ,litAt,mv,selectAt]
    have first : readAt (0 : Fin (k+1)) b (.cons a s) = (a == some b) := by
      change readAt ⟨0,_⟩ b (.cons a s) = _
      simp [readAt,litAt,mv,selectAt,mv_one]
    rw [List.finRange_succ,List.filter_cons,first,List.filter_map]
    simp only [Function.comp_def,shift]
    cases b <;> cases a with
    | none => simp_all [tl,tr]
    | some t => cases t <;> simp_all [tl,tr]

theorem top_zero (s : Tri c.n) (hl : tl s < c.a) (hr : tr s < c.b) (t : Top c) :
    strong booleanF2 (input s) (.top t) = false := by
  change booleanF2.m (wire t.bs Bool booleanF2 (input s)) (term (t.tail++t.extra) Bool booleanF2 (input s)) = false
  rw [wire_in,← term_cat,
    ← List.append_assoc,t.split,term_cat]
  let ok : Index c → Bool := fun i => readBase (c:=c) s (i,t.side)
  have hcount : ((indices c).filter ok).length < t.xs.length := by
    rw [t.size]
    have no (xs : List (Fin c.z)) : xs.filter (fun _ => false) = [] := by
      induction xs <;> simp_all
    simp [indices,List.filter_map,Function.comp_def,ok,readBase,count_side,width,no]
    split <;> assumption
  have hzero : term (sideWord t.side t.xs) Bool booleanF2 (input s) = false := by
    cases he : term (sideWord t.side t.xs) Bool booleanF2 (input s) with
    | false => rfl
    | true =>
      have hf (xs : List (Index c)) (hh : term (sideWord t.side xs) Bool booleanF2 (input s) = true) :
          xs.filter ok = xs := by
        induction xs with
        | nil => rfl
        | cons i xs ih =>
          change (ok i && term (sideWord t.side xs) Bool booleanF2 (input s)) = true at hh
          obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hh
          simp [h1,ih h2]
      have hsub := (t.sub.filter ok).length_le
      rw [hf _ he] at hsub
      omega
  rw [hzero]; rfl

def atomLit (x : Lit c) : List (Tri c.n) :=
  let v := match x.1.1 with
    | .inl i => [litAt i x.1.2]
    | .inr _ => []
  if x.2 then oneTri c.n :: v else v

def imageWord (w : Word c) := prodTri (w.map atomLit)

theorem imageWord_bound (w : Word c) : ∀ t ∈ imageWord w, td t ≤ w.length := by
  have h : ∀ p ∈ w.map atomLit, ∀ t ∈ p, td t ≤ 1 := by
    intro p hp t ht
    obtain ⟨⟨⟨i,b⟩,u⟩,_,rfl⟩ := List.mem_map.mp hp
    cases i <;> cases u <;> simp [atomLit] at ht <;>
      first | (rcases ht with h|h <;> subst t <;> simp [td_oneTri,litAt_td]) | (subst t; simp [td_oneTri,litAt_td])
  simpa [imageWord] using prodTri_bound _ 1 h

theorem word_sound (s : Tri c.n) (w : Word c) :
    pv (imageWord w) s = term w Bool booleanF2 (input s) := by
  have litSound (x : Lit c) : pv (atomLit x) s = lit booleanF2 (input s) x := by
    rw [lit_in]
    rcases x with ⟨⟨i,b⟩,u⟩
    cases i <;> cases u <;> simp [atomLit,pv,mv_one,readLit,readBase,readAt]
  unfold imageWord term evMono
  rw [pv_prodTri]; simp only [List.map_map,Function.comp_def,litSound]; rfl

def image : Atom c → List (Tri c.n)
  | .var (.inl v) => imageWord [(v,false)]
  | .var (.inr b) => imageWord b.val
  | .pair (.inl i) true w _ => mulTri (noneRep i) (imageWord w)
  | _ => []

theorem image_bd (hr : 0 < c.r) (j : Atom c) : ∀ t ∈ image j, td t ≤ c.r := by
  intro t h
  cases j with
  | var v =>
    cases v with
    | inl x => exact Nat.le_trans (imageWord_bound (c:=c) [(x,false)] _ h) hr
    | inr b => exact Nat.le_trans (imageWord_bound b.val _ h) b.property.2
  | pair i sg w hw =>
    cases i with
    | inr i => simp [image] at h
    | inl i =>
      cases sg with
      | false => simp [image] at h
      | true => exact Nat.le_trans (mulTri_bound _ _ _ _ (noneRep_bound i) (imageWord_bound w) t h) (by omega)
  | _ => simp [image] at h

theorem pair_sound (s : Tri c.n) (i : Index c) (u : Bool) (w : Word c) (h : w.length < c.r) :
    pv (image (.pair i u w h)) s = strong booleanF2 (input s) (.pair i u w h) := by
  cases i with
  | inr j => cases u <;> rfl
  | inl j =>
    cases u with
    | false =>
      change false = (readAt j true s && (readAt j false s && term w Bool booleanF2 (input s)))
      rw [← Bool.and_assoc,readAt_exclusive]; rfl
    | true =>
      rw [image,pv_mulTri,noneRep_sound,word_sound]
      change ((!readAt j true s && !readAt j false s) && _) =
        (xor true (readAt j true s) && (xor true (readAt j false s) && term w Bool booleanF2 (input s)))
      simp [Bool.and_assoc]

theorem image_strong (s : Tri c.n) (hl : tl s < c.a) (hr : tr s < c.b) (j : Atom c) :
    pv (image j) s = strong booleanF2 (input s) j := by
  cases j with
  | var v =>
    cases v with
    | inl x =>
      rw [image,word_sound]
      change (readBase s x && true) = readBase s x
      simp
    | inr b => rw [image,word_sound]; exact (gate_in s b).symm
  | boolean i =>
    change false = (input s i && xor true (input s i))
    cases input s i <;> rfl
  | top t => exact (top_zero s hl hr t).symm
  | pair i u w h => exact pair_sound s i u w h
  | last b =>
    change false = (xor true (input s (.inr b)) && term b.val Bool booleanF2 (input s))
    rw [gate_in]; cases term b.val Bool booleanF2 (input s) <;> rfl
  | guard b p x t h =>
    change false = (input s (.inr b) && (term p Bool booleanF2 (input s) && xor true (lit booleanF2 (input s) x)))
    rw [gate_in,h,term_cat]
    change false = ((term p Bool booleanF2 (input s) && (lit booleanF2 (input s) x && term t Bool booleanF2 (input s))) && _)
    cases term p Bool booleanF2 (input s) <;> cases lit booleanF2 (input s) x <;> simp

theorem image_cross (s : Bits c.n) (j : Atom c) :
    pv (image j) (cross s) = weak booleanF2 (input (cross s)) j := by
  cases j with
  | var v =>
    cases v with
    | inl x =>
      rw [image,word_sound]
      change (readBase (cross s) x && true) = readBase (cross s) x
      simp
    | inr b => rw [image,word_sound]; exact (gate_in _ b).symm
  | pair i sg w hw =>
    cases i with
    | inr i => rfl
    | inl i =>
      cases sg with
      | false => rfl
      | true =>
        rw [image,pv_mulTri,noneRep_sound]
        simp [xor00Value,readAt_cross,weak,booleanF2]
  | _ => rfl

theorem obstruction {d : Nat} (ha : 0 < c.a) (hr : 0 < c.r) (h : HasRef c d) :
    optimum c.a c.b ≤ c.r*d := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact abstract_ordinary_source_lower c.a c.b ha p image
    (fun s => strong booleanF2 (input s)) (fun s => weak booleanF2 (input (cross s))) d c.r hp
    (image_bd hr) (fun s => hs _ booleanF2 (input s)) (fun s => hw _ booleanF2 (input (cross s)))
    image_strong image_cross

end TwoTail.Tail

namespace TwoTail.Pack
open Gates Template Tail
variable {R : Type} {c : Code} {d k : Nat}

def plus (s t : Form c) : Form c := fun R o e => o.a (s R o e) (t R o e)
def times (s t : Form c) : Form c := fun R o e => o.m (s R o e) (t R o e)

/-- A source expression of bounded degree. When `b` is true the expression
    must also vanish on clearing every placeholder. -/
def Lifted (c : Code) (b : Bool) (d : Nat) (f : Form c) : Prop :=
  ∃ p : Source (Atom c), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Env c R), certEval o (strong o e) p = f R o e) ∧
    (b = true → ∀ (R : Type) (o : F2Ops R) (e : Env c R), certEval o (weak o e) p = o.z)

variable {a b : Bool} {s t : Form c}

theorem Lifted.relax (h : Lifted c a d s) (bound : d ≤ k) (hb : b = true → a = true) :
    Lifted c b k s := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact ⟨p,fun w h' => Nat.le_trans (hp w h') bound,hs,fun u => hw (hb u)⟩

theorem Lifted.changeForm (h : Lifted c a d s)
    (eq : ∀ (R : Type) (o : F2Ops R) (e : Env c R), s R o e = t R o e) : Lifted c a d t := by
  rw [← show s = t from funext fun R => funext fun o => funext fun e => eq R o e]
  exact h

theorem azRight (o : F2Ops R) (x : R) : o.a x o.z = x := by rw [o.ac, o.az]
theorem muRight (o : F2Ops R) (x : R) : o.m x o.u = x := by rw [o.mc, o.mu]
theorem mzRight (o : F2Ops R) (x : R) : o.m x o.z = o.z := by rw [o.mc, o.mz]
theorem distRight (o : F2Ops R) (x y z : R) : o.m (o.a x y) z = o.a (o.m x z) (o.m y z) := by
  rw [o.mc _ z, o.dist, o.mc z x, o.mc z y]

theorem catEval (o : F2Ops R) (v : Atom c → R) (p r : Source (Atom c)) :
    certEval o v (p ++ r) = o.a (certEval o v p) (certEval o v r) := by
  induction p with
  | nil => exact (o.az _).symm
  | cons w p ih =>
    change o.a (evMono o.u o.m v w) (certEval o v (p ++ r)) =
      o.a (o.a (evMono o.u o.m v w) (certEval o v p)) (certEval o v r)
    rw [ih, o.aa]

theorem Lifted.add (h : Lifted c a d s) (h' : Lifted c a d t) : Lifted c a d (plus s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨p ++ r, ?_, ?_, ?_⟩
  · intro w hm
    exact (List.mem_append.mp hm).elim (hp w) (hr w)
  · intro R o e
    rw [catEval,hs,ht]; rfl
  · intro h R o e
    rw [catEval,hw h,hv h,o.az]

def crossProd {α : Type} (p r : Source α) := p.flatMap fun u => r.map fun v => u ++ v

theorem wordCat {α : Type} (o : F2Ops R) (v : α → R) (w z : List α) :
    evMono o.u o.m v (w ++ z) = o.m (evMono o.u o.m v w) (evMono o.u o.m v z) := by
  induction w with
  | nil => exact (o.mu _).symm
  | cons i w ih =>
    change o.m (v i) (evMono o.u o.m v (w ++ z)) =
      o.m (o.m (v i) (evMono o.u o.m v w)) (evMono o.u o.m v z)
    rw [ih,o.ma]

theorem rowEval (o : F2Ops R) (v : Atom c → R) (w : List (Atom c))
    (r : Source (Atom c)) : certEval o v (r.map (w ++ ·)) =
      o.m (evMono o.u o.m v w) (certEval o v r) := by
  induction r with
  | nil => exact (mzRight o _).symm
  | cons z r ih =>
    change o.a (evMono o.u o.m v (w ++ z)) (certEval o v (r.map (w ++ ·))) =
      o.m (evMono o.u o.m v w) (o.a (evMono o.u o.m v z) (certEval o v r))
    rw [wordCat o,ih,o.dist]

theorem crossEval (o : F2Ops R) (v : Atom c → R) (p r : Source (Atom c)) :
    certEval o v (crossProd p r) = o.m (certEval o v p) (certEval o v r) := by
  induction p with
  | nil => exact (o.mz _).symm
  | cons w p ih =>
    change certEval o v (r.map (w ++ ·) ++ crossProd p r) =
      o.m (o.a (evMono o.u o.m v w) (certEval o v p)) (certEval o v r)
    rw [catEval,rowEval,ih,distRight]

theorem Lifted.mul (h : Lifted c a d s) (h' : Lifted c b k t) :
    Lifted c (a || b) (d+k) (times s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨crossProd p r, ?_, ?_, ?_⟩
  · intro w hm
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hm
    rw [List.length_append]
    exact Nat.add_le_add (hp u hu) (hr v hv')
  · intro R o e
    rw [crossEval,hs,ht]; rfl
  · intro h R o e
    rw [crossEval]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [hw h,o.mz]
    · rw [hv h,mzRight]

theorem cat {u v : Word c} (h : Lifted c a d (term u)) (h' : Lifted c b k (term v)) :
    Lifted c (a || b) (d+k) (term (u ++ v)) := by
  apply (h.mul h').changeForm
  intro R o e
  exact (term_cat u v o e).symm

theorem one (c : Code) (d : Nat) : Lifted c false d (term []) :=
  ⟨[[]],by simp,fun _ o _ => azRight o _,by simp⟩

theorem varL (v : Var c) : Lifted c false 1 (fun _ _ x => x v) := by
  refine ⟨[[.var v]],by simp,?_,by simp⟩
  intro R o e
  change o.a (o.m (e v) o.u) o.z = _
  rw [azRight,muRight]

theorem slot (j : Atom c) (h : ∀ R (o : F2Ops R) (e : Env c R), weak o e j = o.z) :
    Lifted c true 1 (fun _ o e => strong o e j) := by
  refine ⟨[[j]],by simp,?_,?_⟩
  · intro R o e
    change o.a (o.m (strong o e j) o.u) o.z = _
    rw [azRight,muRight]
  · intro _ R o e
    change o.a (o.m (weak o e j) o.u) o.z = _
    rw [azRight,muRight,h]

theorem oneLit (x : Lit c) : Lifted c false 1 (term [x]) := by
  rcases x with ⟨x,b⟩
  cases b with
  | false =>
    apply (varL (.inl x)).changeForm
    intro R o e; exact (muRight o _).symm
  | true =>
    apply ((one c 1).add (varL (.inl x))).changeForm
    intro R o e; exact (muRight o _).symm

/-- Telescope the genuine guards: no auxiliary equation slot is assumed. -/
theorem guards (b : Block c) (p t : Word c) (he : b.val = p ++ t) :
    Lifted c true 1 (fun R o e => o.m (e (.inr b)) (o.a (term p R o e) (term b.val R o e))) := by
  induction t generalizing p with
  | nil =>
    rw [List.append_nil] at he
    refine ⟨[],by simp,?_,by intros; rfl⟩
    intro R o e
    change o.z = o.m (e (.inr b)) (o.a (term p R o e) (term b.val R o e))
    rw [← he,o.self,mzRight]
  | cons x t ih =>
    have ht := ih (p++[x]) (by simp [List.append_assoc,he])
    apply ((slot (.guard b p x t he) (by intros; rfl)).add ht).changeForm
    intro R o e
    simp only [plus,strong,term_cat p [x] o e,← o.dist]
    change o.m (e (.inr b)) (o.a (o.m (term p R o e) (o.a o.u (lit o e x)))
      (o.a (o.m (term p R o e) (o.m (lit o e x) o.u)) (term b.val R o e))) = _
    rw [o.dist (term p R o e),muRight,muRight,o.aa,← o.aa (o.m (term p R o e) _),o.self,o.az]

theorem delta (b : Block c) :
    Lifted c true 1 (fun R o e => o.a (e (.inr b)) (term b.val R o e)) := by
  apply ((guards b [] b.val rfl).add (slot (.last b) (by intros; rfl))).changeForm
  intro R o e
  change o.a (o.m (e (.inr b)) (o.a o.u (term b.val R o e)))
    (o.m (o.a o.u (e (.inr b))) (term b.val R o e)) = _
  rw [o.dist,muRight,distRight,o.mu,o.aa,o.ac (term b.val R o e),← o.aa (o.m _ _),o.self,o.az]

theorem decode (b : Block c) : Lifted c false 1 (term b.val) := by
  have h : Lifted c false 1 _ := (delta b).relax (Nat.le_refl _) (by simp)
  apply ((varL (.inr b)).add h).changeForm
  intro R o e
  unfold plus; rw [← o.aa,o.self,o.az]

theorem short (w : Word c) (hw : w.length ≤ c.r) : Lifted c false 1 (term w) := by
  by_cases h : 2 ≤ w.length
  · exact decode ⟨w,h,hw⟩
  cases w with
  | nil => exact one c _
  | cons i w =>
    cases w with
    | nil => exact oneLit i
    | cons => simp [List.length_cons] at h

theorem pack (w : Word c) (hw : w.length ≤ c.r*d) : Lifted c false d (term w) := by
  induction d generalizing w with
  | zero =>
    have e : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst w; exact one c _
  | succ d ih =>
    rw [Nat.mul_succ] at hw
    have h := cat (short (w.take c.r) (by simp; omega)) (ih (w.drop c.r) (by simp; omega))
    rw [List.take_append_drop, Nat.add_comm 1] at h
    exact h

theorem repair (bs : List (Block c)) :
    Lifted c true bs.length (plus (wire bs) (term (joinBlocks bs))) := by
  induction bs with
  | nil => exact ⟨[],by simp,fun R o e => (o.self o.u).symm,by intros; rfl⟩
  | cons b bs ih =>
    have hd : Lifted c false bs.length (term (joinBlocks bs)) := by
      have hw : (joinBlocks bs).length ≤ c.r*bs.length := by
        clear ih
        induction bs with
        | nil => simp [joinBlocks]
        | cons b bs hb =>
          change (b.val ++ joinBlocks bs).length ≤ _
          rw [List.length_append,List.length_cons,Nat.mul_succ]
          have := b.property.2; omega
      exact pack _ hw
    rw [List.length_cons,Nat.add_comm]
    apply (((varL (.inr b)).mul ih).add ((delta b).mul hd)).changeForm
    intro R o e
    change o.a (o.m (e (.inr b)) (o.a (wire bs R o e) (term (joinBlocks bs) R o e)))
      (o.m (o.a (e (.inr b)) (term b.val R o e)) (term (joinBlocks bs) R o e)) =
      o.a (o.m (e (.inr b)) (wire bs R o e)) (term (b.val ++ joinBlocks bs) R o e)
    rw [term_cat,o.dist,distRight,o.aa,← o.aa (o.m (e (.inr b)) (term (joinBlocks bs) R o e)),o.self,o.az]

theorem pairLift (i : Fin c.n) (sg : Bool) (w : Word c) (hr : 0 < c.r) (hd : 0 < d)
    (hw : w.length + 1 ≤ c.r*d) : Lifted c true d (term (pairWord (.inl i) sg w)) := by
  let u := w.take (c.r-1)
  let v := w.drop (c.r-1)
  have hu : u.length < c.r := by simp [u]; omega
  have hv : v.length ≤ c.r*(d-1) := by
    have eq : c.r*d = c.r*(d-1) + c.r := by rw [← Nat.mul_succ, show (d-1).succ = d by omega]
    simp [v]; omega
  have h₁ : Lifted c true 1 (term (pairWord (.inl i) sg u)) :=
    slot (.pair (.inl i) sg u hu) (by intros; rfl)
  have h := cat h₁ (pack v hv)
  have eq : pairWord (c:=c) (.inl i) sg u ++ v = pairWord (.inl i) sg w := by
    simp [pairWord,u,v]
  rw [eq,show 1+(d-1) = d from by omega] at h
  exact h

theorem split_blocks (hr : 2 ≤ c.r) (w : Word c) :
    ∃ bs : List (Block c), ∃ v : Word c, joinBlocks bs ++ v = w ∧
      (∀ b ∈ bs, b.val.length = c.r) ∧ v.length < c.r := by
  by_cases h : w.length < c.r
  · exact ⟨[],w,rfl,by simp,h⟩
  let g : Block c := ⟨w.take c.r,by simp [Nat.le_of_not_lt h,hr],by simp; omega⟩
  obtain ⟨bs,v,he,hf,hv⟩ := split_blocks hr (w.drop c.r)
  refine ⟨g::bs,v,?_,?_,hv⟩
  · change (w.take c.r ++ joinBlocks bs) ++ v = _
    rw [List.append_assoc,he,List.take_append_drop]
  · intro b hb
    rcases List.mem_cons.mp hb with hh|hh
    · subst b; simp [g,Nat.le_of_not_lt h]
    · exact hf b hh
termination_by w.length
decreasing_by simp; omega

theorem full_size (bs : List (Block c)) (hf : ∀ b ∈ bs, b.val.length = c.r) :
    (joinBlocks bs).length = c.r * bs.length := by
  induction bs with
  | nil => simp [joinBlocks]
  | cons b bs ih =>
    change (b.val ++ joinBlocks bs).length = _
    rw [List.length_append, hf b (by simp), ih (fun u hu => hf u (by simp [hu])),List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem widths (hr : 2 ≤ c.r) (fit : ∀ b, Fits c.r (width c b)) : Within c := by
  refine ⟨?_,fun b => Nat.add_le_add_right b.property.2 _,fun w h => by omega⟩
  intro t
  have ht : t.tail.length < c.r := (t.shape.resolve_left (by intro h; omega)).2
  have eq := congrArg List.length t.split
  rw [List.length_append,full_size _ t.full,sideWord,List.length_map,t.size] at eq
  rcases t.short with hs|hs
  · rw [hs,List.length_nil,Nat.add_zero]
    have h := fit t.side
    unfold Fits at h
    rw [← eq,Nat.add_comm (c.r * _),Nat.add_mul_div_left _ _ (by omega : c.r > 0),
      Nat.div_eq_of_lt ht,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht] at h
    exact h
  · rw [hs.2.1,List.length_nil,Nat.zero_add]; exact hs.2.2

end TwoTail.Pack

namespace TwoTail.Pack
open Tail Template Gates
variable {c : Code} {d : Nat}

theorem budget (r d : Nat) (hd : 0 < d) : r*(d-1) + r = r*d := by
  rw [← Nat.mul_succ,show (d-1).succ = d by omega]

theorem short_top (s : Bool) (xs : List (Index c)) (hxs : xs.Sublist (indices c))
    (hx : xs.length = width c s) (hp : 0 < xs.length) (hd : 0 < d)
    (shape : c.r = 1 ∨ (2 ≤ c.r ∧ xs.length < c.r))
    (m : Word c) (hm : xs.length + m.length ≤ c.r*d) :
    Lifted c true d (term (sideWord s xs ++ m)) := by
  let u := m.take (c.r-xs.length)
  let v := m.drop (c.r-xs.length)
  have hb := budget c.r d hd
  have hv : v.length ≤ c.r*(d-1) := by simp [v]; omega
  have hs : (c.r = 1 ∧ ([] : List (Block c)) = []) ∨ (2 ≤ c.r ∧ (sideWord s xs).length < c.r) := by
    simp [sideWord]; omega
  have hu : u = [] ∨ (2 ≤ c.r ∧ ([] : List (Block c)) = [] ∧ (sideWord s xs).length + u.length ≤ c.r+1) := by
    rcases shape with h | h
    · left; simp [u,h,show 1-xs.length = 0 by omega]
    · right; exact ⟨h.1,rfl,by simp [u,sideWord]; omega⟩
  let t : Top c := ⟨s,xs,hxs,hx,[],sideWord s xs,rfl,by simp,hs,u,hu⟩
  have hs₁ : Lifted c true 1 (term (sideWord s xs ++ u)) := by
    apply (slot (.top t) (by intros; rfl)).changeForm
    intro R o e
    exact o.mu _
  have ht := cat hs₁ (pack v hv)
  have he : (sideWord s xs ++ u) ++ v = sideWord s xs ++ m := by simp [u,v,List.append_assoc]
  rw [he,show 1+(d-1)=d by omega] at ht
  exact ht

theorem long_top (s : Bool) (xs : List (Index c)) (hxs : xs.Sublist (indices c))
    (hx : xs.length = width c s) (hr : 2 ≤ c.r) (hd : 0 < d)
    (bs : List (Block c)) (tail : Word c) (split : joinBlocks bs ++ tail = sideWord s xs)
    (hf : ∀ b ∈ bs, b.val.length = c.r) (ht : tail.length < c.r) (hb : 0 < bs.length)
    (m : Word c) (hm : xs.length + m.length ≤ c.r*d) :
    Lifted c true d (term (sideWord s xs ++ m)) := by
  have eq := congrArg List.length split
  rw [List.length_append,full_size _ hf,sideWord,List.length_map] at eq
  have hd' : bs.length ≤ d := Nat.le_of_mul_le_mul_left (by omega : c.r*bs.length ≤ c.r*d) (by omega)
  have hbudget := budget c.r d hd
  have hcost : c.r ≤ c.r * bs.length := Nat.le_mul_of_pos_right _ hb
  have h₁ : m.length ≤ c.r*(d-1) := by omega
  have h₂ : (tail++m).length ≤ c.r*(d-bs.length) := by rw [List.length_append,Nat.mul_sub]; omega
  let t : Top c := ⟨s,xs,hxs,hx,bs,tail,split,hf,.inr ⟨hr,ht⟩,[],.inl rfl⟩
  have ht₁ : Lifted c true 1 (times (wire bs) (term tail)) := by
    apply (slot (.top t) (by intros; rfl)).changeForm
    intro R o e
    change o.m (wire bs R o e) (term (tail++[]) R o e) = _
    rw [List.append_nil]; rfl
  have a : Lifted c true d (times (times (wire bs) (term tail)) (term m)) :=
    (ht₁.mul (pack m h₁)).relax (by omega) (by simp)
  have b : Lifted c true d (times (plus (wire bs) (term (joinBlocks bs))) (term (tail++m))) :=
    ((repair bs).mul (pack _ h₂)).relax (by omega) (by simp)
  apply (a.add b).changeForm
  intro R o e
  simp only [plus,times,← split,List.append_assoc,term_cat]
  rw [o.ma,distRight,← o.aa,o.self,o.az]

theorem use_top (s : Bool) (xs : List (Index c)) (hxs : xs.Sublist (indices c))
    (hx : xs.length = width c s) (hp : 0 < xs.length) (hr : 0 < c.r) (hd : 0 < d)
    (m : Word c) (hm : xs.length + m.length ≤ c.r*d) :
    Lifted c true d (term (sideWord s xs ++ m)) := by
  by_cases h : c.r = 1
  · exact short_top s xs hxs hx hp hd (.inl h) m hm
  have hr' : 2 ≤ c.r := by omega
  obtain ⟨bs,tail,he,hf,ht⟩ := split_blocks hr' (sideWord s xs)
  by_cases hb : 0 < bs.length
  · exact long_top s xs hxs hx hr' hd bs tail he hf ht hb m hm
  · have eq := congrArg List.length he
    rw [List.length_append,full_size _ hf,sideWord,List.length_map,
      show bs.length = 0 by omega,Nat.mul_zero] at eq
    exact short_top s xs hxs hx hp hd (.inr ⟨hr',by omega⟩) m hm

end TwoTail.Pack

namespace TwoTail.Assembly
open Gates Template Pack
open Tail (sw sw_diff pascal_zero below_high pascal_diag)
variable {M d : Nat} {R : Type} {c : Code}

abbrev Profile := Nat → Bool

def up (f : Profile) : Profile := fun k => f (k+1)
def diff (f : Profile) : Profile := fun k => xor (f k) (f (k+1))
def supports {M : Nat} : List (Fin M) → Profile → List (List (Fin M))
  | [], f => if f 0 then [[]] else []
  | i::is, f => supports is f ++ (supports is (up f)).map (i :: ·)

def word (x : (Fin M) → Base c) (b : Bool) (s : List (Fin M)) : Word c := s.map fun i => (x i,b)

def slides (x u : (Fin M) → Base c) (pre : Word c) : List (Fin M) → List (Word c)
  | [] => []
  | i::is =>
    let t := pre ++ word u false is
    ((x i,false)::(u i,false)::t) :: ((x i,true)::(u i,true)::t) ::
      slides x u (pre ++ [(x i,true)]) is

def total (o : F2Ops R) (e : Env c R) : List (Word c) → R
  | [] => o.z
  | w::ws => o.a (term w R o e) (total o e ws)

theorem totalCat (o : F2Ops R) (e : Env c R) (ws zs : List (Word c)) :
    total o e (ws ++ zs) = o.a (total o e ws) (total o e zs) := by
  induction ws with
  | nil => exact (o.az _).symm
  | cons w ws ih => simp only [List.cons_append,total,ih,o.aa]

theorem shuffle (o : F2Ops R) (a b c d : R) :
    o.a (o.a a b) (o.a c d) = o.a (o.a a c) (o.a b d) := by
  rw [o.aa,← o.aa b c,o.ac b c,o.aa c b,← o.aa a c]

theorem twoXor (o : F2Ops R) (x u : R) :
    o.a (o.m x u) (o.m (o.a o.u x) (o.a o.u u)) = o.a u (o.a o.u x) := by
  rw [distRight,o.mu,o.dist x,muRight]
  let v := o.m x u
  change o.a v (o.a (o.a o.u u) (o.a x v)) = o.a u (o.a o.u x)
  rw [o.ac x v,← o.aa,shuffle,o.self,o.az,o.ac o.u u,o.aa]

theorem slideAlgebra (o : F2Ops R) (x u p a b : R) :
    o.a (o.m x (o.m u (o.m p b)))
      (o.a (o.m (o.a o.u x) (o.m (o.a o.u u) (o.m p b)))
        (o.m (o.m p (o.a o.u x)) (o.a a b))) =
    o.m p (o.a (o.m (o.a o.u x) a) (o.m u b)) := by
  rw [← o.aa,← o.ma x u,← o.ma (o.a o.u x) (o.a o.u u),← distRight,twoXor]
  rw [← o.ma _ p b,o.mc _ p,o.ma p,o.ma p,← o.dist p]
  let v := o.a o.u x
  change o.m p (o.a (o.m (o.a u v) b) (o.m v (o.a a b))) = _
  rw [distRight,o.dist v,shuffle,o.self,azRight,o.ac (o.m u b)]

theorem slidesSum (o : F2Ops R) (e : Env c R) (x u : (Fin M) → Base c)
    (is : List (Fin M)) (pre : Word c) :
    total o e (slides x u pre is) = o.m (term pre R o e)
      (o.a (term (word x true is) R o e) (term (word u false is) R o e)) := by
  induction is generalizing pre with
  | nil =>
    change o.z = o.m (term pre R o e) (o.a o.u o.u)
    rw [o.self,mzRight]
  | cons i is ih =>
    simp only [slides,total,ih]
    have cat (p r : Word c) : term (p ++ r) R o e = o.m (term p R o e) (term r R o e) :=
      wordCat o (lit o e) p r
    have cons (l : Lit c) (w : Word c) : term (l :: w) R o e = o.m (lit o e l) (term w R o e) := rfl
    simp only [cons,cat,word,List.map_cons]
    change o.a (o.m (e (.inl (x i))) (o.m (e (.inl (u i))) _))
      (o.a (o.m (o.a o.u (e (.inl (x i)))) (o.m (o.a o.u (e (.inl (u i)))) _))
      (o.m (o.m (term pre R o e) (o.m (o.a o.u (e (.inl (x i)))) o.u)) _)) = _
    rw [muRight]
    exact slideAlgebra o (e (.inl (x i))) (e (.inl (u i))) (term pre R o e)
      (term (word x true is) R o e) (term (word u false is) R o e)

theorem corrected (o : F2Ops R) (e : Env c R) (x u : (Fin M) → Base c) (rs : List (List (Fin M))) :
    total o e (rs.map (word u false) ++ rs.flatMap (slides x u [])) = total o e (rs.map (word x true)) := by
  rw [totalCat]
  induction rs with
  | nil => exact o.az _
  | cons s rs ih =>
    simp only [List.map_cons,List.flatMap_cons,total,totalCat,slidesSum]
    change o.a (o.a _ _) (o.a (o.m o.u _) _) = _
    rw [o.mu,shuffle,ih, o.ac (term (word x true s) R o e),← o.aa,o.self,o.az]

/-- Evaluate the symmetric multilinear polynomial with the specified
    coefficient at each cardinality, using the constant/linear split. -/
def spine (o : F2Ops R) (v : (Fin M) → R) : List (Fin M) → Profile → R
  | [], f => if f 0 then o.u else o.z
  | i::is, f => o.a (spine o v is f) (o.m (v i) (spine o v is (up f)))

theorem factored (o : F2Ops R) (e : Env c R) (x : (Fin M) → Base c) (b : Bool) (i : (Fin M))
    (ss : List (List (Fin M))) :
    total o e ((ss.map (i :: ·)).map (word x b)) =
      o.m (lit o e (x i,b)) (total o e (ss.map (word x b))) := by
  induction ss with
  | nil => exact (mzRight o _).symm
  | cons s ss ih =>
    simp only [List.map_cons,total,ih,o.dist]
    rfl

theorem spineSum (o : F2Ops R) (e : Env c R) (x : (Fin M) → Base c) (b : Bool)
    (is : List (Fin M)) (f : Profile) :
    total o e ((supports is f).map (word x b)) = spine o (fun i => lit o e (x i,b)) is f := by
  induction is generalizing f with
  | nil =>
    cases h : f 0
    · simp [supports,spine,h,total]
    · simp only [supports,spine,h,↓reduceIte,List.map_cons,List.map_nil,total,azRight]; rfl
  | cons i is ih =>
    simp only [supports,spine,List.map_append,totalCat,factored,ih]

theorem spineDiff (o : F2Ops R) (v : (Fin M) → R) (is : List (Fin M)) (f : Profile) :
    spine o v is (diff f) = o.a (spine o v is f) (spine o v is (up f)) := by
  induction is generalizing f with
  | nil => cases h : f 0 <;> cases h' : f 1 <;> simp [spine,diff,up,h,h',o.self,o.az,azRight]
  | cons i is ih =>
    simp only [spine,show up (diff f) = diff (up f) from rfl,ih,o.dist]
    exact shuffle o _ _ _ _

def partitionOK : Nat → Profile → Profile → Bool → Bool
  | 0, f, g, b => xor (f 0) (g 0) == b
  | n+1, f, g, b => partitionOK n f (diff g) b && partitionOK n (up f) (up g) false

theorem partition (o : F2Ops R) (v : (Fin M) → R) (is : List (Fin M)) (f g : Profile) (b : Bool)
    (h : partitionOK is.length f g b = true) :
    o.a (spine o v is f) (spine o (fun i => o.a o.u (v i)) is g) = if b then o.u else o.z := by
  induction is generalizing f g b with
  | nil =>
    simp only [List.length_nil,partitionOK,beq_iff_eq] at h
    subst b
    cases h : f 0 <;> cases k : g 0 <;> simp [spine,h,k,o.self,o.az,azRight]
  | cons i is ih =>
    simp only [List.length_cons,partitionOK,Bool.and_eq_true] at h
    have lo := ih f (diff g) b h.1
    have hi := ih (up f) (up g) false h.2
    rw [spineDiff] at lo
    simp only [Bool.false_eq_true,↓reduceIte] at hi
    rw [spine,spine,distRight,o.mu,← o.aa (spine o _ is g),shuffle,← o.dist,hi,mzRight,azRight,lo]


theorem profile_diff (a : Nat) : diff (profile (a+1)) = profile a := by
  funext i
  cases i with
  | zero => cases a <;> rfl
  | succ i =>
    cases a with
    | zero =>
      have h : pascal i 0 = true := by cases i <;> rfl
      simp [diff,profile,pascal,h]
    | succ a =>
      simp only [diff,profile,pascal]
      cases pascal i a <;> cases pascal i (a+1) <;> rfl

theorem truth (i a : Nat) : sw i (profile a) = decide (a ≤ i) := by
  induction i generalizing a with
  | zero => cases a <;> rfl
  | succ i ih =>
    cases a with
    | zero =>
      have he : diff (profile 0) = profile 0 := by funext k; cases k <;> rfl
      rw [← sw_diff,show Tail.gx (profile 0) (Tail.up (profile 0)) = profile 0 from he,ih]
      simp
    | succ a =>
      rw [← sw_diff,show Tail.gx (profile (a+1)) (Tail.up (profile (a+1))) = profile a from profile_diff _,ih]
      simp

theorem sw_shift (i : Nat) (f : Profile) : sw i (up f) = xor (sw i f) (sw (i+1) f) := by
  change sw i (Tail.up f) = xor (sw i f) (xor (sw i f) (sw i (Tail.up f)))
  cases sw i f <;> cases sw i (Tail.up f) <;> rfl

theorem from_values (n : Nat) (f g : Profile) (b : Bool)
    (h : ∀ i, i ≤ n → xor (sw i f) (sw (n-i) g) = b) : partitionOK n f g b = true := by
  induction n generalizing f g b with
  | zero => exact beq_iff_eq.mpr (h 0 (Nat.le_refl _))
  | succ n ih =>
    rw [partitionOK,Bool.and_eq_true]
    constructor
    · apply ih
      intro i hi
      rw [show sw (n-i) (diff g) = sw (n-i+1) g from sw_diff _ _,show n-i+1=n+1-i by omega]
      exact h _ (by omega)
    · apply ih
      intro i hi
      have h1 := h i (by omega)
      have h2 := h (i+1) (by omega)
      rw [show n+1-i=n-i+1 by omega] at h1
      rw [show n+1-(i+1)=n-i by omega] at h2
      rw [sw_shift,sw_shift]
      exact (by decide : ∀ a b c d : Bool, xor a d = xor b c → xor (xor a b) (xor c d) = false)
        _ _ _ _ (h1.trans h2.symm)

theorem critical_ok (a b n : Nat) (ha : 0 < a) (hb : 0 < b) (hn : n = a+b-1) :
    partitionOK n (profile a) (profile b) true = true := by
  apply from_values
  intro i hi
  rw [truth,truth]
  by_cases h : a ≤ i
  · simp [h,show ¬b ≤ n-i by omega]
  · simp [h,show b ≤ n-i by omega]

/-- Complementing all inputs does not increase degree. -/
theorem transfer (n : Nat) (f g : Profile) (b : Bool) (h : partitionOK n f g b = true)
    (k : Nat) (hk : k ≤ n) (hb : k = 0 → b = false)
    (hz : ∀ j, k ≤ j → j ≤ n → f j = false) : g k = false := by
  induction n generalizing f g b k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    simp [partitionOK,hb rfl,hz 0 (by omega) (by omega)] at h
    exact h
  | succ n ih =>
    rw [partitionOK,Bool.and_eq_true] at h
    cases k with
    | zero =>
      have h0 := ih f (diff g) b h.1 0 (by omega) hb (fun j _ hj => hz j (by omega) (by omega))
      have h1 := ih (up f) (up g) false h.2 0 (by omega) (by simp)
        (fun j _ hj => hz (j+1) (by omega) (by omega))
      change g 1 = false at h1
      simpa [diff,h1] using h0
    | succ k =>
      exact ih (up f) (up g) false h.2 k (by omega) (by simp)
        (fun j hj hu => hz (j+1) (by omega) (by omega))

theorem profile_min (a i : Nat) (h : profile a i = true) : a ≤ i := by
  cases a with
  | zero => omega
  | succ a =>
    cases i with
    | zero => contradiction
    | succ i =>
      by_cases hi : i < a
      · rw [profile,pascal_zero _ _ hi] at h; contradiction
      · omega

theorem opt_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < optimum a b := by
  have h : profile a a = true := by cases a with
    | zero => omega
    | succ a => exact pascal_diag a
  exact Nat.lt_of_lt_of_le ha (below_high (N:=a+b-1) (by omega) h)

theorem right_le (a b : Nat) (ha : 0 < a) (hb : 0 < b) (i : Nat) (hi : i ≤ a+b-1)
    (hp : profile b i = true) : i ≤ optimum a b := by
  by_cases h : i ≤ optimum a b
  · exact h
  have he := transfer _ _ _ _ (critical_ok a b (a+b-1) ha hb rfl) i hi (by intro he; omega) (by
    intro j hj hj'
    cases hq : profile a j with
    | false => rfl
    | true => have hu : j ≤ optimum a b := below_high hj' hq; omega)
  rw [he] at hp; contradiction

theorem support_info (ids : List (Fin M)) (f : Profile) (xs : List (Fin M)) (h : xs ∈ supports ids f) :
    xs.Sublist ids ∧ f xs.length = true := by
  induction ids generalizing f xs with
  | nil =>
    cases hf : f 0 with
    | false => simp [supports,hf] at h
    | true => simp [supports,hf] at h; subst xs; exact ⟨.slnil,hf⟩
  | cons i ids ih =>
    rw [supports,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨hs,hf⟩ := ih f xs h; exact ⟨hs.cons i,hf⟩
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
      obtain ⟨hs,hf⟩ := ih (up f) ys hy
      exact ⟨hs.cons_cons i,hf⟩

def base (c : Code) (b : Bool) (i : Fin c.n) : Base c := (.inl i,b)

theorem lift_slide (hr : 0 < c.r) (hd : 0 < d) (pre : Word c) (is : List (Fin c.n))
    (hw : pre.length + is.length ≤ c.r*d) :
    ∀ w ∈ slides (base c true) (base c false) pre is, Lifted c true d (term w) := by
  induction is generalizing pre with
  | nil => simp [slides]
  | cons i is ih =>
    intro w h
    simp only [slides,List.mem_cons] at h
    have hlen : (pre ++ word (base c false) false is).length + 1 ≤ c.r*d := by
      simp only [List.length_append,word,List.length_map]; simp only [List.length_cons] at hw; omega
    rcases h with h|h|h
    · subst w; exact pairLift i false _ hr hd hlen
    · subst w; exact pairLift i true _ hr hd hlen
    · exact ih _ (by simp only [List.length_append,List.length_cons,List.length_nil]; simp only [List.length_cons] at hw; omega) _ h

theorem lift_side (hr : 0 < c.r) (hd : 0 < d) (b : Bool) (xs : List (Fin c.n))
    (hs : xs.Sublist (List.finRange c.n)) (hp : 0 < width c b)
    (hlo : width c b ≤ xs.length) (hhi : xs.length ≤ c.r*d) :
    Lifted c true d (term (word (base c b) false xs)) := by
  let ys : List (Index c) := (xs.take (width c b)).map Sum.inl
  let m := word (base c b) false (xs.drop (width c b))
  have hys : ys.Sublist (indices c) :=
    (((List.take_sublist (width c b) xs).trans hs).map Sum.inl).trans (List.sublist_append_left _ _)
  have he : ys.length = width c b := by simp [ys,hlo]
  have hz : ys.length + m.length ≤ c.r*d := by simp [m,word,he]; omega
  have hx := use_top b ys hys he (by omega) hr hd m hz
  have eq : sideWord b ys ++ m = word (base c b) false xs := by
    simp [sideWord,ys,m,word,List.map_map,Function.comp_def,base,-List.map_append]
  rw [eq] at hx; exact hx

end TwoTail.Assembly

namespace TwoTail.Assembly
open Gates Template Pack Tail
variable {c : Code} {d : Nat}

theorem accumulate (ws : List (Word c)) (h : ∀ w ∈ ws, Lifted c true d (term w)) :
    Lifted c true d (fun _ o e => total o e ws) := by
  induction ws with
  | nil => exact ⟨[],by simp,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons w ws ih => exact (h w (by simp)).add (ih fun u hu => h u (by simp [hu]))

theorem upper (ha : 0 < c.a) (hb : 0 < c.b) (hn : c.a+c.b-1 ≤ c.n) (hr : 0 < c.r)
    (bound : optimum c.a c.b ≤ c.r*d) : HasRef c d := by
  have hd : 0 < d := by
    have := opt_pos _ _ ha hb
    cases d with
    | zero => simp at bound; omega
    | succ => omega
  let ids := (List.finRange c.n).take (c.a+c.b-1)
  have sz : ids.length = c.a+c.b-1 := by simp [ids,hn]
  have sub : ids.Sublist (List.finRange c.n) := List.take_sublist _ _
  let x := base c true
  let u := base c false
  let ls := supports ids (profile c.a)
  let rs := supports ids (profile c.b)
  let ws := ls.map (word x false) ++ (rs.map (word u false) ++ rs.flatMap (slides x u []))
  have needed : ∀ w ∈ ws, Lifted c true d (term w) := by
    intro w hw
    simp only [ws,List.mem_append,List.mem_map,List.mem_flatMap] at hw
    rcases hw with ⟨ys,hy,rfl⟩ | ⟨ys,hy,rfl⟩ | ⟨ys,hy,hw⟩
    · obtain ⟨hs,hf⟩ := support_info ids (profile c.a) ys hy
      have hl := hs.length_le
      rw [sz] at hl
      exact lift_side hr hd true ys (hs.trans sub) ha (profile_min _ _ hf) (Nat.le_trans (below_high hl hf) bound)
    · obtain ⟨hs,hf⟩ := support_info ids (profile c.b) ys hy
      have hl := hs.length_le
      rw [sz] at hl
      exact lift_side hr hd false ys (hs.trans sub) hb (profile_min _ _ hf)
        (Nat.le_trans (right_le _ _ ha hb _ hl hf) bound)
    · obtain ⟨hs,hf⟩ := support_info ids (profile c.b) ys hy
      have hl := hs.length_le
      rw [sz] at hl
      have hw' := Nat.le_trans (right_le _ _ ha hb _ hl hf) bound
      exact lift_slide hr hd [] ys (by simpa using hw') w hw
  obtain ⟨p,hp,hs,hw⟩ := accumulate ws needed
  refine ⟨p,hp,?_,hw rfl⟩
  intro R o e
  rw [hs]
  change total o e ws = o.u
  unfold ws ls rs
  rw [totalCat,corrected,spineSum,spineSum]
  exact partition o (fun i => e (.inl (x i))) ids _ _ true (critical_ok _ _ _ ha hb sz)

theorem ceiling (q r d : Nat) (hr : 0 < r) : (q+r-1)/r ≤ d ↔ q ≤ r*d := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hr,Nat.mul_comm (d+1),Nat.mul_succ]; omega

theorem minDegree (ha : 0 < c.a) (hb : 0 < c.b) (hn : c.a+c.b-1 ≤ c.n) (hr : 0 < c.r) :
    Exact c ((optimum c.a c.b + c.r - 1)/c.r) := by
  exact ⟨upper ha hb hn hr ((ceiling _ _ _ hr).mp (Nat.le_refl _)),
    fun d h => (ceiling _ _ _ hr).mpr (obstruction ha hr h)⟩

/-- The single-layer extension is definitional even before adding the
    contradictory top constraints. -/
def extension (x : Base c → Bool) : Env c Bool
  | .inl i => x i
  | .inr b => boolProd (b.val.map fun l => if l.2 then xor true (x l.1) else x l.1)

theorem ext_wire (x : Base c → Bool) (b : Block c) :
    extension x (.inr b) = term b.val Bool booleanF2 (extension x) := rfl

theorem eq_inputs (x : Base c → Bool) (z : Env c Bool) (h : Defines x z) (w : Word c) :
    term w Bool booleanF2 z = term w Bool booleanF2 (extension x) := by
  have hh : lit booleanF2 z = lit booleanF2 (extension x) := by
    funext l; simp only [lit,h.1,extension]
  unfold term evMono; rw [hh]

theorem ext_defined (x : Base c → Bool) : Defines x (extension x) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro b p l t h
    change (extension x (.inr b) && (term p Bool booleanF2 (extension x) && xor true (lit booleanF2 (extension x) l))) = false
    rw [ext_wire,h,term_cat]
    change ((term p Bool booleanF2 (extension x) && (lit booleanF2 (extension x) l && term t Bool booleanF2 (extension x))) && _) = false
    cases term p Bool booleanF2 (extension x) <;> cases lit booleanF2 (extension x) l <;> simp
  · intro b
    change (xor true (extension x (.inr b)) && term b.val Bool booleanF2 (extension x)) = false
    rw [ext_wire]; cases term b.val Bool booleanF2 (extension x) <;> rfl

theorem ext_unique (x : Base c → Bool) (z : Env c Bool) (h : Defines x z) : z = extension x := by
  funext i
  cases i with
  | inl i => exact h.1 i
  | inr b =>
    rw [ext_wire,← eq_inputs x z h]
    cases hb : z (.inr b) with
    | false =>
      have h0 : (xor true (z (.inr b)) && term b.val Bool booleanF2 z) = false := h.2.2 b
      simpa [hb] using h0.symm
    | true =>
      have hh (p t : Word c) (he : b.val = p ++ t) (hp : term p Bool booleanF2 z = true) :
          term b.val Bool booleanF2 z = true := by
        induction t generalizing p with
        | nil => rw [he,List.append_nil]; exact hp
        | cons l t ih =>
          have hg : (z (.inr b) && (term p Bool booleanF2 z && xor true (lit booleanF2 z l))) = false :=
            h.2.1 b p l t he
          have hl : lit booleanF2 z l = true := by simpa [hb,hp] using hg
          apply ih (p++[l]) (by simp [List.append_assoc,he])
          rw [term_cat,hp]
          change (true && (lit booleanF2 z l && true)) = true
          simp [hl]
      exact (hh [] b.val rfl rfl).symm

theorem fidelity (c : Code) : Conservative c := by
  intro x
  refine ⟨extension x,ext_defined x,fun z => ext_unique x z,?_⟩
  intro t
  have wire_eq (bs : List (Block c)) :
      wire bs Bool booleanF2 (extension x) = term (joinBlocks bs) Bool booleanF2 (extension x) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change (extension x (.inr b) && wire bs Bool booleanF2 (extension x)) =
        term (b.val ++ joinBlocks bs) Bool booleanF2 (extension x)
      rw [ih,ext_wire,term_cat]; rfl
  rw [strong,wire_eq,← term_cat,← List.append_assoc,t.split]

end TwoTail.Assembly

theorem solution : ∀ n z a b : Nat, 0 < a → 0 < b → a+b-1 ≤ n →
    TwoTail.Exact ⟨n,z,a,b,1⟩ (TwoTail.optimum a b) ∧
    ∀ r : Nat, 2 ≤ r → TwoTail.Fits r a → TwoTail.Fits r b →
      TwoTail.Conservative ⟨n,z,a,b,r⟩ ∧ TwoTail.Within ⟨n,z,a,b,r⟩ ∧
      TwoTail.Exact ⟨n,z,a,b,r⟩ ((TwoTail.optimum a b + r-1)/r) := by
  intro n z a b ha hb hn
  constructor
  · have h := TwoTail.Assembly.minDegree (c:=⟨n,z,a,b,1⟩) ha hb hn (Nat.zero_lt_succ 0)
    simpa using h
  · intro r hr fa fb
    refine ⟨TwoTail.Assembly.fidelity _,TwoTail.Pack.widths hr ?_,
      TwoTail.Assembly.minDegree ha hb hn (by change 0 < r; omega)⟩
    intro side
    cases side
    · exact fb
    · exact fa
