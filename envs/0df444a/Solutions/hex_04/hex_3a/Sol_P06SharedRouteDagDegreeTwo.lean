-- Prove2me | solution 1 for P06SharedRouteDagDegreeTwo
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:23:43.032362+00:00
-- url     : https://prove2.me/submissions/d9851a02-40c2-4f01-b291-943efe1e9857

import Definitions.hex_7d.hex_37.Def_P06RouteDag

namespace ActiveRoute
open Template Gates
variable {R : Type} {g : Network} {n k : Nat}
abbrev Form := (R : Type) → F2Ops R → Env R → R

def Can (g : Network) (n : Nat) (f : Form) : Prop :=
  ∃ p : Source (Atom g), p.length ≤ n ∧ (∀ w ∈ p, w.length ≤ 2) ∧
    (∀ R (o : F2Ops R) (e : Env R), eval o (strong o e) p = f R o e) ∧
    (∀ R (o : F2Ops R) (e : Env R), eval o (weak o e) p = o.z)

theorem azRight (o : F2Ops R) (x : R) : o.a x o.z = x := by rw [o.ac, o.az]
theorem muRight (o : F2Ops R) (x : R) : o.m x o.u = x := by rw [o.mc, o.mu]
theorem mzRight (o : F2Ops R) (x : R) : o.m x o.z = o.z := by rw [o.mc, o.mz]
theorem distRight (o : F2Ops R) (x y z : R) : o.m (o.a x y) z = o.a (o.m x z) (o.m y z) := by
  rw [o.mc _ z, o.dist, o.mc z x, o.mc z y]

theorem catEval (o : F2Ops R) (v : Atom g → R) (p r : Source (Atom g)) :
    eval o v (p ++ r) = o.a (eval o v p) (eval o v r) := by
  induction p with
  | nil => exact (o.az _).symm
  | cons w p ih =>
    change o.a (evMono o.u o.m v w) (eval o v (p ++ r)) =
      o.a (o.a (evMono o.u o.m v w) (eval o v p)) (eval o v r)
    rw [ih, o.aa]

variable {f h : Form}

theorem Can.add (hf : Can g n f) (hh : Can g k h) :
    Can g (n+k) (fun R o e => o.a (f R o e) (h R o e)) := by
  obtain ⟨p,lp,hp,hs,hw⟩ := hf
  obtain ⟨q,lq,hq,ht,hv⟩ := hh
  refine ⟨p++q,by rw [List.length_append]; omega,?_,?_,?_⟩
  · intro w he; exact (List.mem_append.mp he).elim (hp w) (hq w)
  · intro R o e; rw [catEval,hs,ht]
  · intro R o e; rw [catEval,hw,hv,o.az]

theorem Can.change (hf : Can g n f) (hn : n ≤ k)
    (he : ∀ R (o : F2Ops R) (e : Env R), f R o e = h R o e) : Can g k h := by
  obtain ⟨p,lp,hp,hs,hw⟩ := hf
  exact ⟨p,by omega,hp,fun R o e => (hs R o e).trans (he R o e),hw⟩

theorem single (j : Atom g) (hj : ∀ R (o : F2Ops R) (e : Env R), weak o e j = o.z) :
    Can g 1 (fun _ o e => strong o e j) := by
  refine ⟨[[j]],by simp,by simp,?_,?_⟩
  · intro R o e
    change o.a (o.m (strong o e j) o.u) o.z = _
    rw [azRight,muRight]
  · intro R o e
    change o.a (o.m (weak o e j) o.u) o.z = _
    rw [azRight,muRight,hj]

theorem hit (c : Clause) (hc : c ∈ g.flatMap rows) :
    Can g 1 (fun _ o e => value o e c) := single (.slot c hc) (by intros; rfl)

theorem weighted (v : Nat) (c : Clause) (hc : c ∈ g.flatMap rows) :
    Can g 1 (fun _ o e => o.m (e (.signal v)) (value o e c)) := by
  refine ⟨[[.var (.signal v),.slot c hc]],by simp,by simp,?_,?_⟩
  · intro R o e
    change o.a (o.m (e (.signal v)) (o.m (value o e c) o.u)) o.z = _
    rw [azRight,muRight]
  · intro R o e
    change o.a (o.m (e (.signal v)) (o.m o.z o.u)) o.z = _
    rw [azRight,o.mz,mzRight]

theorem and_eq (o : F2Ops R) (w v t : R) :
    o.a (o.a (o.m w (o.a o.u v)) (o.m v (o.m w (o.a o.u t))))
      (o.m (o.a o.u w) (o.m v t)) = o.a w (o.m v t) := by
  rw [← o.ma v w,o.mc v w,o.ma w v,o.dist v,o.dist w o.u v,muRight,muRight,
      o.dist w,o.aa w,← o.aa (o.m w v),o.self,o.az,distRight,o.mu,o.aa,
      o.ac (o.m v t),← o.aa (o.m w _),o.self,o.az]

theorem and_gate (w v q : Nat) (sg : Bool)
    (ha : .andA w v ∈ g.flatMap rows) (hb : .andB w q sg ∈ g.flatMap rows)
    (hc : .andC w v q sg ∈ g.flatMap rows) : Can g 3 (fun _ o e =>
      o.a (e (.signal w)) (o.m (e (.signal v)) (sign o sg (e (.query q))))) := by
  apply (((hit _ ha).add (weighted v _ hb)).add (hit _ hc)).change (by decide)
  intro R o e; exact and_eq o _ _ _

theorem eq_pair (o : F2Ops R) (v w : R) :
    o.a (o.m (o.a o.u v) w) (o.m v (o.a o.u w)) = o.a v w := by
  rw [distRight,o.mu,o.dist v,muRight,o.aa,o.ac v (o.m v w),← o.aa (o.m v w),o.self,o.az,o.ac]

theorem xor_gate (o : F2Ops R) (v t w : R) :
    o.a (o.a (o.m (o.a o.u v) (o.m (o.a o.u t) w)) (o.m (o.a o.u v) (o.m t (o.a o.u w))))
      (o.a (o.m v (o.m (o.a o.u t) (o.a o.u w))) (o.m v (o.m t w))) = o.a (o.a v t) w := by
  have h : o.a o.u (o.a o.u w) = w := by rw [← o.aa,o.self,o.az]
  have he := eq_pair o t (o.a o.u w)
  rw [h] at he
  rw [← o.dist,eq_pair,← o.dist v,he,← o.aa t o.u,o.ac t o.u,o.aa o.u t,eq_pair,o.aa]

def flow (o : F2Ops R) (e : Env R) : List Nat → R
  | [] => o.z
  | v::vs => o.a (e (.signal v)) (flow o e vs)

theorem balance (m : Nat) (a : Action) (h : (m,a) ∈ g) :
    Can g 6 (fun _ o e => o.a (flow o e (inputs a)) (flow o e (outputs m a))) := by
  have inc (c : Clause) (hc : c ∈ rows (m,a)) : c ∈ g.flatMap rows := List.mem_flatMap.mpr ⟨_,h,hc⟩
  cases a with
  | fork v q =>
    have h₁ := and_gate m v q false (inc _ (by simp [rows])) (inc _ (by simp [rows])) (inc _ (by simp [rows]))
    have h₂ := and_gate (m+1) v q true (inc _ (by simp [rows])) (inc _ (by simp [rows])) (inc _ (by simp [rows]))
    apply (h₁.add h₂).change (by decide)
    intro R o e
    simp only [sign,inputs,outputs,flow,azRight,↓reduceIte,Bool.false_eq_true]
    let w := e (.signal m)
    let z := e (.signal (m+1))
    let u := e (.signal v)
    let t := e (.query q)
    change o.a (o.a w (o.m u t)) (o.a z (o.m u (o.a o.u t))) = o.a u (o.a w z)
    rw [o.aa,← o.aa (o.m u t),o.ac (o.m u t) z,o.aa z,← o.dist,o.ac o.u t,
      ← o.aa t,o.self,o.az,muRight,← o.aa,o.ac]
  | merge v t =>
    have l := (hit (.parity m v t false false) (inc _ (by simp [rows]))).add
      (hit (.parity m v t false true) (inc _ (by simp [rows])))
    have r := (hit (.parity m v t true false) (inc _ (by simp [rows]))).add
      (hit (.parity m v t true true) (inc _ (by simp [rows])))
    apply (l.add r).change (by decide)
    intro R o e
    simp only [inputs,outputs,flow,azRight]
    exact xor_gate o (e (.signal v)) (e (.signal t)) (e (.signal m))
  | copy v =>
    apply ((hit (.same m v false) (inc _ (by simp [rows]))).add
      (hit (.same m v true) (inc _ (by simp [rows])))).change (by decide)
    intro R o e
    simp only [inputs,outputs,flow,azRight]; exact eq_pair o _ _
  | leaf v =>
    apply ((weighted v (.unit v) (inc _ (by simp [rows]))).add (hit (.endAt v) (inc _ (by simp [rows])))).change (by decide)
    intro R o e
    simp only [inputs,outputs,flow,value,azRight]
    rw [o.dist,muRight,o.aa,o.self,azRight]

theorem perm_flow (o : F2Ops R) (e : Env R) {l l' : List Nat} (p : l.Perm l') : flow o e l = flow o e l' := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [flow,ih]
  | swap a b l => simp only [flow]; rw [← o.aa,o.ac (e (.signal b)),o.aa]
  | trans _ _ ih jh => exact ih.trans jh

theorem flow_append (o : F2Ops R) (e : Env R) (xs ys : List Nat) :
    flow o e (xs++ys) = o.a (flow o e xs) (flow o e ys) := by
  induction xs with
  | nil => exact (o.az _).symm
  | cons i xs ih => simp only [List.cons_append,flow,ih,o.aa]

theorem collect {m : Nat} {xs : List Nat} {p : Network} (sc : Schedule m xs p)
    (sub : ∀ j ∈ p, j ∈ g) : Can g (6*p.length) (fun _ o e => flow o e xs) := by
  induction sc with
  | done => exact ⟨[],by simp,by simp,by intros; rfl,by intros; rfl⟩
  | reorder perm _ ih =>
    apply (ih sub).change (Nat.le_refl _)
    intro R o e; exact (perm_flow o e perm).symm
  | @step m a rest p old sc ih =>
    apply ((balance m a (sub _ (by simp))).add (ih (fun j hj => sub j (by simp [hj])))).change (by simp; omega)
    intro R o e
    simp only [flow_append]
    rw [o.aa,← o.aa (flow o e (outputs m a)),o.self,o.az]

theorem upper (h : Schedule 1 [0] g) : ∃ p : Source (Atom g), p.length ≤ 6*g.length+1 ∧ Refutation p 2 := by
  obtain ⟨p,hp,hb,hs,hw⟩ := (collect h (g:=g) (by simp)).add (single .start (by intros; rfl))
  refine ⟨p,hp,hb,?_,hw⟩
  intro R o e; rw [hs]
  change o.a (o.a (e (.signal 0)) o.z) (o.a o.u (e (.signal 0))) = o.u
  rw [azRight,o.ac o.u,← o.aa,o.self,o.az]

end ActiveRoute

namespace ActiveRoute
open Template Gates
variable {g : Network} {m : Nat}

def bits : F2Ops Bool where
  z := false
  u := true
  a := xor
  m := (· && ·)
  az := by decide
  aa := by decide
  ac := by decide
  self := by decide
  mu := by decide
  mz := by decide
  ma := by decide
  mc := by decide
  dist := by decide

/-- Evaluate at zero queries. A fresh pair of outputs copies the previous
    signal to the second branch only. -/
def follows (u : Nat → Bool) : Nat × Action → Prop
  | (m,.fork v _) => u m = false ∧ u (m+1) = u v
  | (m,.merge v w) => u m = xor (u v) (u w)
  | (m,.copy v) => u m = u v
  | (_,.leaf _) => True

def nextBit (u : Nat → Bool) (a : Action) (i : Nat) : Bool :=
  match a with
  | .fork v _ => if i = 0 then false else u v
  | .merge v w => xor (u v) (u w)
  | .copy v => u v
  | .leaf _ => false

theorem realize {l : List Nat} (h : Schedule m l g) (u : Nat → Bool) :
    ∃ z, (∀ i, i < m → z i = u i) ∧ ∀ j ∈ g, follows z j := by
  induction h generalizing u with
  | done => exact ⟨u,by simp,by simp⟩
  | reorder _ _ ih => exact ih u
  | @step m a rest g old _ ih =>
    let w : Nat → Bool := fun i => if i < m then u i else nextBit u a (i-m)
    obtain ⟨z,hz,hg⟩ := ih w
    have prior (i : Nat) (hi : i < m) : z i = u i := (hz i (by omega)).trans (if_pos hi)
    refine ⟨z,prior,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · cases a with
      | leaf _ => trivial
      | fork v q =>
        have hv := prior v (old _ (by simp [inputs]))
        have h₀ := hz m (by simp [outputs])
        have h₁ := hz (m+1) (by simp [outputs])
        simp [follows,h₀,h₁,hv,w,nextBit,show ¬ m+1 < m by omega]
      | merge v t =>
        have hv := prior v (old _ (by simp [inputs]))
        have ht := prior t (old _ (by simp [inputs]))
        have h₀ := hz m (by simp [outputs])
        simp [follows,h₀,hv,ht,w,nextBit]
      | copy v =>
        have hv := prior v (old _ (by simp [inputs]))
        have h₀ := hz m (by simp [outputs])
        simp [follows,h₀,hv,w,nextBit]
    · exact hg j hj

def env (u : Nat → Bool) (b : Bool) : Env Bool
  | .query _ => false
  | .signal i => u i
  | .leaf _ => b

def column (b : Bool) : Clause → Bool
  | .unit _ => !b
  | _ => false

theorem actual (u : Nat → Bool) (j : Nat × Action) (h : follows u j) (b : Bool)
    (hl : b = true → ∀ i, u i = false) (c : Clause) (hc : c ∈ rows j) :
    value bits (env u b) c = column b c := by
  rcases j with ⟨m,a⟩
  cases a with
  | fork v q =>
    change u m = false ∧ u (m+1) = u v at h
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hv : u v <;>
      simp [value,env,sign,column,bits,h.1,h.2,hv]
  | copy v =>
    change u m = u v at h
    simp [rows] at hc
    rcases hc with rfl|rfl <;> cases hv : u v <;> simp [value,env,sign,column,bits,h,hv]
  | merge v w =>
    change u m = xor (u v) (u w) at h
    simp [rows] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> cases hv : u v <;> cases hw : u w <;>
      simp [value,env,sign,column,bits,h,hv,hw]
  | leaf v =>
    simp [rows] at hc
    rcases hc with rfl|rfl
    · simp [value,env,bits,column]
    · cases b with
      | false => simp [value,env,bits,column]
      | true => simp [value,env,bits,column,hl rfl]

def square (a b c d : Bool) := xor (xor a b) (xor c d)

theorem square_poly (p : Source (Atom g)) (hp : ∀ w ∈ p, w.length ≤ 1)
    (a b c d : Atom g → Bool)
    (h : ∀ j, square (a j) (b j) (c j) (d j) = false) :
    square (eval bits a p) (eval bits b p) (eval bits c p) (eval bits d p) = false := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    have hw := hp w (by simp)
    have hs := ih fun u hu => hp u (by simp [hu])
    have hmono : square (evMono true (· && ·) a w) (evMono true (· && ·) b w)
        (evMono true (· && ·) c w) (evMono true (· && ·) d w) = false := by
      cases w with
      | nil => rfl
      | cons i w =>
        have he : w = [] := by simpa using hw
        subst w; simpa [evMono] using h i
    have add_ok : ∀ i j k l r s t u : Bool, square i j k l = false → square r s t u = false →
        square (xor i r) (xor j s) (xor k t) (xor l u) = false := by decide +kernel
    exact add_ok _ _ _ _ _ _ _ _ hmono hs

theorem lower (h : Schedule 1 [0] g) (d : Nat) (p : Source (Atom g)) (hp : Refutation p d) : 2 ≤ d := by
  by_cases hd : 2 ≤ d
  · exact hd
  obtain ⟨s,hs,hg⟩ := realize h (fun _ => true)
  have h0 : s 0 = true := hs 0 (by omega)
  let z : Nat → Bool := fun _ => false
  have hz (j : Nat × Action) : follows z j := by
    rcases j with ⟨m,a⟩; cases a <;> simp [follows,z]
  have hv : ∀ j : Atom g, square (weak bits (env s true) j) (strong bits (env s false) j)
      (strong bits (env z true) j) (strong bits (env z false) j) = false := by
    intro j
    cases j with
    | var v =>
      cases v with
      | query => rfl
      | signal i => cases hsi : s i <;> simp [square,weak,strong,env,z,hsi]
      | leaf => rfl
    | boolean v =>
      have hb (e : Env Bool) : strong (g:=g) bits e (.boolean v) = false := by
        change (e v && xor true (e v)) = false
        cases e v <;> rfl
      rw [hb,hb,hb]; rfl
    | start => simp [square,weak,strong,env,bits,h0,z]
    | slot c hc =>
      obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hc
      simp only [strong,weak,actual s j (hg j hj) false (by simp) c hr,
        actual z j (hz j) true (by intros; rfl) c hr,actual z j (hz j) false (by simp) c hr]
      cases c <;> rfl
  have hsq := square_poly p (fun w hw => Nat.le_trans (hp.1 w hw) (by omega)) _ _ _ _ hv
  rw [hp.2.2,hp.2.1,hp.2.1,hp.2.1] at hsq
  contradiction

end ActiveRoute

theorem solution : ∀ g : ActiveRoute.Network, ActiveRoute.Schedule 1 [0] g → ActiveRoute.Exact g := by
  intro g h; exact ⟨ActiveRoute.upper h,ActiveRoute.lower h⟩
