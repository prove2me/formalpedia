-- Prove2me | solution 1 for DynApproxIdx.Main.replay_array_correct
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T23:16:03.889541+00:00
-- url     : https://prove2.me/submissions/1be6d993-8464-4b08-9f2d-cf60551209bc

import Definitions.hex_ca.hex_42.Def_DynApproxIdx_Main_ReplayArray

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.ReplayArray

/-- The extra slot at index 4s keeps the modulus inactive even when the
right shift writes the new last character of a full text. -/
private theorem addressChecks (R s i n : ℕ) (u : NatState)
    (hr : 200 + 8*s < R) (hs : u.mem 129 = s) (hi : i < 64)
    (hv : u.mem i = n) (hn : n ≤ 4*s) :
    (addr i).small R u.mem ∧ (addr i).eval u.mem = 160+n := by
  constructor
  · change 160 < R ∧ (Outside 64 i ∧ u.mem i < R) ∧
      (4 < R ∧ 129 < R ∧ Outside 64 129 ∧ u.mem 129 < R) ∧ 1 < R
    unfold Outside
    omega
  · change 160 + u.mem i % (4 * u.mem 129 + 1) = _
    rw [hv, hs, Nat.mod_eq_of_lt (by omega : n < 4*s+1)]

private theorem samePut (u : NatState) (p x : ℕ) : (u.put p x).mem p = x :=
  Function.update_self _ _ _
private theorem diffPut (u : NatState) (p x j : ℕ) (h : j ≠ p) :
    (u.put p x).mem j = u.mem j := Function.update_of_ne h _ _

private theorem rightRun (R s p n : ℕ) (u : NatState) (hp : u.mem 45 = p) (hn : u.mem 5 = n)
    (hpn : p ≤ n) (hr : 200+8*s < R) (hs : u.mem 129 = s) (hcap : n ≤ 4*s)
    (hsmall : ∀ i, p ≤ i → i < n → u.mem (160+i) < R) :
    ∃ v, BEval R right u (3*(n-p)+1) v ∧ v.input = u.input ∧ v.output = u.output ∧
      (∀ j, j ≠ 5 → (j ≤ 160+p ∨ 160+n < j) → v.mem j = u.mem j) ∧
      (∀ i, p ≤ i → i < n → v.mem (160+(i+1)) = u.mem (160+i)) := by
  induction n generalizing u with
  | zero =>
    refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
    simp only [Nat.zero_sub, Nat.mul_zero, Nat.zero_add]
    apply Executes.stop <;> simp [Expr.small, Expr.eval, Outside, hp, hn]
    omega
  | succ n ih =>
    by_cases hn' : p = n+1
    · refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
      rw [hn', Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      apply Executes.stop <;> simp [Expr.small, Expr.eval, Outside, hp, hn] <;> omega
    have low : p ≤ n := by omega
    let m := u.put (160+(n+1)) (u.mem (160+n))
    let t := m.put 5 n
    have frame (j : ℕ) (h5 : j ≠ 5) (ha : j ≠ 160+(n+1)) : t.mem j = u.mem j := by
      unfold t m
      rw [diffPut _ _ _ _ h5, diffPut _ _ _ _ ha]
    have bod : BEval R (.seq (.store (addr 5) (.load (159 + reg 5)))
        (.set 5 (reg 5 - 1))) u (1+1) t := by
      apply Executes.seq (u := m)
      · have val := hsmall n low (by omega)
        have hx : 159 + (n+1) = 160+n := by omega
        obtain ⟨small, e₁⟩ := addressChecks R s 5 (n+1) u hr hs (by decide) hn hcap
        have e₂ : (Expr.load (159 + reg 5)).eval u.mem = u.mem (160+n) := by
          simp [Expr.eval, RangeTree.RAM.Op.nat, hn, hx]
        unfold m
        rw [← e₁, ← e₂]
        apply Executes.store
        · exact small
        · rw [e₁]; unfold Outside; omega
        · simp [Expr.small, Expr.eval, RangeTree.RAM.Op.nat, Outside, hn, hx]; omega
      · have hm : m.mem 5 = n+1 := by unfold m; rw [diffPut _ _ _ _ (by omega), hn]
        have ev : (reg 5 - 1 : Expr).eval m.mem = n := by change m.mem 5 - 1 = n; omega
        unfold t
        exact ev ▸ (Executes.set (s := m) (r := 5) (e := reg 5 - 1)
          (check := fun s e => e.small R s.mem) (by change (Outside 64 5 ∧ m.mem 5 < R) ∧ 1 < R; unfold Outside; omega))
    obtain ⟨v,hv,inp,out,keep,move⟩ := ih t (by rw [frame 45 (by decide) (by omega), hp]) (samePut _ _ _)
      low (by rw [frame 129 (by decide) (by omega), hs]) (by omega)
      (by intro i hi hj; rw [frame _ (by omega) (by omega)]; exact hsmall _ hi (by omega))
    refine ⟨v, ?_, inp, out, ?_, ?_⟩
    · rw [show 3*(n+1-p)+1 = 1+(1+1)+(3*(n-p)+1) by omega]
      exact Executes.more (by simp [Expr.small, Outside, hp, hn]; omega)
        (by simp [Expr.eval, hp, hn]; omega) bod hv
    · intro j h5 hj
      rw [keep j h5 (by omega), frame j h5 (by omega)]
    · intro i hi hj
      by_cases last : i = n
      · subst i
        rw [keep _ (by omega) (by omega)]
        unfold t m
        rw [diffPut _ _ _ _ (by omega), samePut]
      · rw [move i hi (by omega), frame _ (by omega) (by omega)]

private theorem leftRun (R s n p : ℕ) (u : NatState) (hp : u.mem 45 = p) (hn : u.mem 5 = n)
    (hpn : p < n) (hr : 200+8*s < R) (hs : u.mem 129 = s) (hcap : n ≤ 4*s)
    (hsmall : ∀ i, p < i → i < n → u.mem (160+i) < R) :
    ∃ v, BEval R left u (3*(n-(p+1))+1) v ∧ v.input = u.input ∧ v.output = u.output ∧
      (∀ j, j ≠ 45 → (j < 160+p ∨ 160+(n-1) ≤ j) → v.mem j = u.mem j) ∧
      (∀ i, p ≤ i → i+1 < n → v.mem (160+i) = u.mem (160+(i+1))) := by
  by_cases last : n = p+1
  · refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
    rw [last, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    apply Executes.stop
    · change ((Outside 64 45 ∧ u.mem 45 < R) ∧ 1 < R) ∧ Outside 64 5 ∧ u.mem 5 < R
      unfold Outside; omega
    · change u.mem 5 ≤ u.mem 45 + 1; omega
  have hp' : p+1 < n := by omega
  let m := u.put (160+p) (u.mem (160+(p+1)))
  let t := m.put 45 (p+1)
  have frame (j : ℕ) (h45 : j ≠ 45) (ha : j ≠ 160+p) : t.mem j = u.mem j := by
    unfold t m
    rw [diffPut _ _ _ _ h45, diffPut _ _ _ _ ha]
  have bod : BEval R (.seq (.store (addr 45) (.load (161 + reg 45)))
      (.set 45 (reg 45 + 1))) u (1+1) t := by
    apply Executes.seq (u := m)
    · have val := hsmall (p+1) (by omega) hp'
      have hx : 161 + p = 160+(p+1) := by omega
      obtain ⟨small, e₁⟩ := addressChecks R s 45 p u hr hs (by decide) hp (by omega)
      have e₂ : (Expr.load (161 + reg 45)).eval u.mem = u.mem (160+(p+1)) := by
        change u.mem (161 + u.mem 45) = _; rw [hp, hx]
      unfold m
      rw [← e₁, ← e₂]
      apply Executes.store
      · exact small
      · rw [e₁]; unfold Outside; omega
      · change (161 < R ∧ Outside 64 45 ∧ u.mem 45 < R) ∧ Outside 64 (161+u.mem 45) ∧ u.mem (161+u.mem 45) < R
        rw [hp,hx]; unfold Outside; omega
    · have hm : m.mem 45 = p := by unfold m; rw [diffPut _ _ _ _ (by omega), hp]
      have ev : (reg 45 + 1 : Expr).eval m.mem = p+1 := by change m.mem 45 + 1 = _; omega
      unfold t
      exact ev ▸ (Executes.set (s := m) (r := 45) (e := reg 45 + 1)
        (check := fun s e => e.small R s.mem)
        (by change (Outside 64 45 ∧ m.mem 45 < R) ∧ 1 < R; unfold Outside; omega))
  obtain ⟨v,hv,inp,out,keep,move⟩ := leftRun R s n (p+1) t (samePut _ _ _)
    (by rw [frame 5 (by decide) (by omega), hn]) hp' hr
    (by rw [frame 129 (by decide) (by omega), hs]) hcap
    (by intro i hi hj; rw [frame _ (by omega) (by omega)]; exact hsmall _ (by omega) hj)
  refine ⟨v, ?_, inp, out, ?_, ?_⟩
  · rw [show 3*(n-(p+1))+1 = 1+(1+1)+(3*(n-(p+1+1))+1) by omega]
    refine Executes.more ?_ ?_ bod hv
    · change ((Outside 64 45 ∧ u.mem 45 < R) ∧ 1 < R) ∧ Outside 64 5 ∧ u.mem 5 < R
      unfold Outside; omega
    · change u.mem 45 + 1 < u.mem 5; omega
  · intro j h45 hj
    rw [keep j h45 (by omega), frame j h45 (by omega)]
  · intro i hi hj
    by_cases first : i = p
    · subst i
      rw [keep _ (by omega) (by omega)]
      unfold t m
      rw [diffPut _ _ _ _ (by omega), samePut]
    · rw [move i (by omega) hj, frame _ (by omega) (by omega)]
termination_by n-p
decreasing_by omega

private theorem newWords (T : List ℕ) (p x : ℕ) (u v : ℕ → ℕ)
    (hu : wordsAt u 160 T) (hp : p ≤ T.length)
    (front : ∀ i, i < p → v (160+i) = u (160+i)) (atp : v (160+p) = x)
    (back : ∀ i, p ≤ i → i < T.length → v (160+(i+1)) = u (160+i)) :
    wordsAt v 160 (T.take p ++ x :: T.drop p) := by
  have ht : (T.take p).length = p := by simp [min_eq_left hp]
  intro i hi
  rw [getElem!_pos (T.take p ++ x :: T.drop p) i hi]
  by_cases lt : i < p
  · rw [List.getElem_append_left (by omega), List.getElem_take, front i lt, hu i (by omega),
        getElem!_pos T i (by omega)]
  rw [List.getElem_append_right (by omega)]
  rcases Nat.exists_eq_add_of_le (show p ≤ i by omega) with ⟨j,rfl⟩
  cases j with
  | zero => simpa [ht] using atp
  | succ j =>
    have bound : p+j < T.length := by
      simp only [List.length_append, List.length_cons,List.length_drop,ht] at hi
      omega
    simp only [ht, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_drop]
    change v (160 + (p + j + 1)) = T[p+j]
    rw [back (p+j) (by omega) bound, hu _ bound, getElem!_pos T (p+j) bound]

private theorem lessWords (T : List ℕ) (p : ℕ) (u v : ℕ → ℕ)
    (hu : wordsAt u 160 T) (hp : p < T.length)
    (front : ∀ i, i < p → v (160+i) = u (160+i))
    (back : ∀ i, p ≤ i → i+1 < T.length → v (160+i) = u (160+(i+1))) :
    wordsAt v 160 (T.eraseIdx p) := by
  intro i hi
  have hi' := hi
  rw [List.length_eraseIdx_of_lt hp] at hi'
  rw [getElem!_pos (T.eraseIdx p) i hi, List.getElem_eraseIdx hi]
  split
  · rw [front i (by omega),hu i (by omega), getElem!_pos T i (by omega)]
  · rw [back i (by omega) (by omega),hu (i+1) (by omega), getElem!_pos T (i+1) (by omega)]

theorem editCorrect : EditSpec := by
  refine ⟨?_,?_⟩
  · simp [Cmd.room,Expr.need, editCmd, insertCmd, eraseCmd, right, left, addr]
    decide
  intro R s p T u o hr hs hcap hu hsmall h131 h5 h45 hop
  have sm (i) (hi : i < T.length) : u.mem (160+i) < R := by
    rw [hu i hi, getElem!_pos T i hi]
    exact hsmall _ (List.getElem_mem hi)
  rcases hop with ⟨x,rfl,h4,h46,hx,hp⟩ | ⟨rfl,h4,hp⟩
  · obtain ⟨a,ha,ai,ao,af,ab⟩ :=
      rightRun R s p T.length u h45 h5 hp hr hs hcap (fun i _ h => sm i h)
    have a129 := (af 129 (by decide) (by omega)).trans hs
    have a45 := (af 45 (by decide) (by omega)).trans h45
    have a46 := (af 46 (by decide) (by omega)).trans h46
    let b := a.put (160+p) x
    have ba : BEval R (.store (addr 45) (reg 46)) a 1 b := by
      obtain ⟨small, e₁⟩ := addressChecks R s 45 p a hr a129 (by decide) a45 (by omega)
      have e₂ : (reg 46).eval a.mem = x := a46
      unfold b
      rw [← e₁, ← e₂]
      apply Executes.store
      · exact small
      · rw [e₁]; unfold Outside; omega
      · change Outside 64 46 ∧ a.mem 46 < R; unfold Outside; omega
    have b131 : b.mem 131 = T.length := by
      unfold b
      rw [diffPut _ _ _ _ (by omega),af 131 (by decide) (by omega),h131]
    let v := b.put 131 (T.length + 1)
    have vb : BEval R (.store 131 (.load 131 + 1)) b 1 v := by
      have e : (Expr.load 131 + 1 : Expr).eval b.mem = T.length+1 := by
        change b.mem 131 + 1 = _; omega
      unfold v
      rw [← e]
      apply Executes.store <;> simp [Expr.small,Expr.eval,Outside,b131] <;> omega
    have va (j : ℕ) (h : j ≠ 131) (g : j ≠ 160+p) : v.mem j = a.mem j := by
      unfold v b
      rw [diffPut _ _ _ _ h, diffPut _ _ _ _ g]
    refine ⟨1 + ((3*(T.length-p)+1)+(1+1)),v,by omega,?_,ai,ao,?_,?_,?_⟩
    · refine Executes.yes ?_ ?_ (.seq ha (.seq ba vb))
      · simp [Expr.small,Outside,h4]; omega
      · change u.mem 4 < 1; omega
    · unfold v
      rw [samePut]
      simp [Op.apply, min_eq_left hp]; omega
    · apply newWords T p x u.mem v.mem hu hp
      · intro i hi
        rw [va _ (by omega) (by omega),af _ (by omega) (by omega)]
      · unfold v b
        rw [diffPut _ _ _ _ (by omega),samePut]
      · intro i h hi
        rw [va _ (by omega) (by omega),ab i h hi]
    · intro j hj hpos g h
      rw [va _ g (by omega),af _ (by omega) (by omega)]
  · obtain ⟨a,ha,ai,ao,af,ab⟩ :=
      leftRun R s T.length p u h45 h5 hp hr hs hcap (fun i _ h => sm i h)
    have a131 := (af 131 (by decide) (by omega)).trans h131
    let v := a.put 131 (T.length-1)
    have va : BEval R (.store 131 (.load 131 - 1)) a 1 v := by
      have e : (Expr.load 131 - 1 : Expr).eval a.mem = T.length-1 := by
        change a.mem 131 - 1 = _; omega
      unfold v
      rw [← e]
      apply Executes.store
      · change 131 < R; omega
      · exact Or.inr (show 128 ≤ 131 by decide)
      · change (131 < R ∧ Outside 64 131 ∧ a.mem 131 < R) ∧ 1 < R
        unfold Outside; omega
    refine ⟨1 + ((3*(T.length-(p+1))+1)+1),v,by omega,?_,ai,ao,?_,?_,?_⟩
    · refine Executes.no ?_ ?_ (.seq ha va)
      · simp [Expr.small,Outside,h4]; omega
      · change 1 ≤ u.mem 4; omega
    · unfold v
      rw [samePut,Op.apply,List.length_eraseIdx_of_lt hp]
    · apply lessWords T p u.mem v.mem hu hp
      · intro i hi
        unfold v
        rw [diffPut _ _ _ _ (by omega),af _ (by omega) (by omega)]
      · intro i h hi
        unfold v
        rw [diffPut _ _ _ _ (by omega),ab i h hi]
    · intro j hj hpos g h
      unfold v
      rw [diffPut _ _ _ _ g,af _ (by omega) (by omega)]

private theorem replayPutOther (u : NatState) {j i : ℕ} (x : ℕ) (h : j ≠ i) :
    (u.put i x).mem j = u.mem j := Function.update_of_ne h _ _

private theorem replaySet {R i a : ℕ} {u : NatState} {e : Expr}
    (hs : e.small R u.mem) (he : e.eval u.mem = a) :
    BEval R (.set i e) u 1 (u.put i a) := by
  rw [← he]
  exact .set hs

private theorem replayLoad {R i s b x : ℕ} {u : NatState} {e : Expr}
    (hR : 200+24*s < R) (hi : i < 4*s) (hs : u.mem 129 = s) (hu : u.mem 50 = i)
    (hx : x < R) (he : e.eval u.mem = b) (hb : 128 ≤ b) (hm : u.mem b = x)
    (hsm : logAddr.small R u.mem → e.small R u.mem) :
    (Expr.load e).small R u.mem ∧ (Expr.load e).eval u.mem = x := by
  have ha : logAddr.small R u.mem := by
    change (200 < R ∧ 8 < R ∧ 129 < R ∧ Outside 64 129 ∧ u.mem 129 < R) ∧
      3 < R ∧ Outside 64 50 ∧ u.mem 50 < R
    exact ⟨⟨by omega,by omega,by omega,Or.inr (by decide),by omega⟩,
      by omega,Or.inl (by decide),by omega⟩
  change (e.small R u.mem ∧ Outside 64 (e.eval u.mem) ∧ u.mem (e.eval u.mem) < R) ∧
    u.mem (e.eval u.mem) = x
  rw [he,hm]
  exact ⟨⟨hsm ha, Or.inr hb, hx⟩, rfl⟩

private def replayFrame (s j : ℕ) : Prop :=
  j ≠ 4 ∧ j ≠ 45 ∧ j ≠ 46 ∧ j ≠ 5 ∧ j ≠ 50 ∧ j ≠ 131 ∧
    (j < 160 ∨ 160 + 4*s + 1 ≤ j)

private def replayReady (R : ℕ) (T : List ℕ) (o : Op) (t p x : ℕ) : Prop :=
  (o = .ins p x ∧ t = 0 ∧ p ≤ T.length ∧ x < R) ∨
  (o = .del p ∧ t = 1 ∧ p < T.length ∧ x = 0)

private theorem replayAddrEq {u : NatState} {s i : ℕ} (hs : u.mem 129 = s) (hi : u.mem 50 = i) :
    logAddr.eval u.mem = recordBase s + 3*i := by
  change recordBase (u.mem 129) + 3*u.mem 50 = _
  rw [hs,hi]

private theorem replayRoom (he : EditSpec) : replay.room := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, he.1, by decide, by decide⟩

private theorem replayOne (he : EditSpec) {R s i t p x : ℕ} {u : NatState} {T : List ℕ} {o : Op}
    (hR : 200+24*s < R) (hi : i < 4*s) (hs : u.mem 129 = s) (hu : u.mem 50 = i)
    (hlen : T.length ≤ i) (hl : u.mem 131 = T.length)
    (hw : wordsAt u.mem 160 T) (hxs : ∀ y ∈ T, y < R)
    (h0 : u.mem (recordBase s + 3*i) = t)
    (h1 : u.mem (recordBase s + 3*i + 1) = p)
    (h2 : u.mem (recordBase s + 3*i + 2) = x)
    (hedit : replayReady R T o t p x) :
    ∃ n v, BEval R replayItem u n v ∧ v.input = u.input ∧ v.output = u.output ∧
      v.mem 50 = i+1 ∧ v.mem 131 = (o.apply T).length ∧ wordsAt v.mem 160 (o.apply T) ∧
      ∀ j, replayFrame s j → v.mem j = u.mem j := by
  have hb : 160 ≤ recordBase s + 3*i := by unfold recordBase; omega
  have ht : t < R := by unfold replayReady at hedit; rcases hedit with h|h <;> omega
  have hp : p < R := by unfold replayReady at hedit; rcases hedit with h|h <;> omega
  have hx : x < R := by unfold replayReady at hedit; rcases hedit with h|h <;> omega
  let a := u.put 4 t
  let c := a.put 45 p
  let d := c.put 46 x
  let f := d.put 5 T.length
  have ha : BEval R (.set 4 (.load logAddr)) u 1 a := by
    obtain ⟨hok,heq⟩ := replayLoad hR hi hs hu ht (replayAddrEq hs hu) (by omega) h0 id
    exact replaySet hok heq
  have has : a.mem 129 = s := by simp [a, NatState.put, hs]
  have hai : a.mem 50 = i := by simp [a, NatState.put, hu]
  have hc : BEval R (.set 45 (.load (logAddr+1))) a 1 c := by
    have haddr : (logAddr+1).eval a.mem = recordBase s + 3*i + 1 := by
      change logAddr.eval a.mem + 1 = _
      rw [replayAddrEq has hai]
    have hm : a.mem (recordBase s+3*i+1) = p :=
      (replayPutOther u t (by omega)).trans h1
    obtain ⟨hok,heq⟩ := replayLoad hR hi has hai hp haddr (by omega) hm
      (fun h => ⟨h, show 1 < R by omega⟩)
    exact replaySet hok heq
  have hcs : c.mem 129 = s := by simp [c, NatState.put, has]
  have hci : c.mem 50 = i := by simp [c, NatState.put, hai]
  have hd : BEval R (.set 46 (.load (logAddr+2))) c 1 d := by
    have haddr : (logAddr+2).eval c.mem = recordBase s + 3*i + 2 := by
      change logAddr.eval c.mem + 2 = _
      rw [replayAddrEq hcs hci]
    have hm : c.mem (recordBase s+3*i+2) = x := by
      unfold c a
      rw [replayPutOther _ _ (by omega), replayPutOther _ _ (by omega), h2]
    obtain ⟨hok,heq⟩ := replayLoad hR hi hcs hci hx haddr (by omega) hm
      (fun h => ⟨h, show 2 < R by omega⟩)
    exact replaySet hok heq
  have hdl : d.mem 131 = T.length := by simp [d, c, a, NatState.put, hl]
  have hf : BEval R (.set 5 (.load 131)) d 1 f := by
    refine replaySet ?_ ?_
    swap
    · exact hdl
    exact ⟨show 131 < R by omega, Or.inr (show 128 ≤ 131 by decide),
      show d.mem 131 < R by omega⟩
  have hkeep (j : ℕ) (h4 : j ≠ 4) (h45 : j ≠ 45) (h46 : j ≠ 46) (h5 : j ≠ 5) :
      f.mem j = u.mem j := by
    simp [f,d,c,a,NatState.put,h4,h45,h46,h5]
  have hfw : wordsAt f.mem 160 T := by
    intro j hj
    rw [hkeep _ (by omega) (by omega) (by omega) (by omega), hw j hj]
  have hfs : f.mem 129 = s := (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hs
  have hfl : f.mem 131 = T.length := by simp [f, NatState.put, hdl]
  have hfi : f.mem 50 = i := (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hu
  obtain ⟨n,v,_,hev,hvin,hvout,hvl,hvw,hvf⟩ := he.2 R s p T f o
    (by omega) hfs (by omega) hfw hxs hfl (by simp [f,NatState.put])
    (by simp [f,d,c,NatState.put]) (by
      rcases hedit with ⟨ho,ht',hp',hx'⟩ | ⟨ho,ht',hp',_⟩
      · exact Or.inl ⟨x,ho,by simp [f,d,c,a,NatState.put,ht'],by simp [f,d,NatState.put],hx',hp'⟩
      · exact Or.inr ⟨ho,by simp [f,d,c,a,NatState.put,ht'],hp'⟩)
  have hvi : v.mem 50 = i :=
    (hvf 50 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hfi
  have hinc : BEval R (.set 50 (reg 50 + 1)) v 1 (v.put 50 (i+1)) := by
    apply replaySet
    · exact ⟨⟨Or.inl (show 50 < 64 by decide),show v.mem 50 < R by omega⟩,show 1 < R by omega⟩
    · change v.mem 50 + 1 = _
      rw [hvi]
  refine ⟨_,_,.seq ha (.seq hc (.seq hd (.seq hf (.seq hev hinc)))),hvin,hvout,
    by simp [NatState.put],by simp [NatState.put,hvl],?_,?_⟩
  · intro j hj
    rw [replayPutOther _ _ (by omega), hvw j hj]
  · rintro j ⟨h4,h45,h46,h5,h50,h131,hj⟩
    rw [replayPutOther _ _ h50, hvf j h5 h45 h131 (by omega), hkeep j h4 h45 h46 h5]

private theorem replayFacts {R : ℕ} {es : List Op} {T : List ℕ} (hh : History R es T) :
    T.length ≤ es.length ∧ ∀ y ∈ T, y < R := by
  induction hh with
  | empty => simp
  | @ins es T p x _ hp hx ih =>
    refine ⟨?_, ?_⟩
    · simp only [Op.apply,List.length_append,List.length_cons,List.length_take,
        List.length_drop,List.length_nil]
      omega
    · intro y hy
      simp only [Op.apply,List.mem_append,List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      · exact ih.2 y (List.mem_of_mem_take hy)
      · exact hx
      · exact ih.2 y (List.mem_of_mem_drop hy)
  | @del es T p _ hp ih =>
    refine ⟨?_,fun y hy => ih.2 y (List.mem_of_mem_eraseIdx hy)⟩
    simp only [Op.apply,List.length_eraseIdx_of_lt hp,List.length_append,
      List.length_cons,List.length_nil]
    omega

private def replayInitial (u : NatState) : NatState := (u.put 131 0).put 50 0

/-- After an edit prefix, the loop can resume at the next record. Any
execution of that suffix extends to an execution from the initial state. -/
private def replayPrefix (R s : ℕ) (u : NatState) (es : List Op) (T : List ℕ) : Prop :=
  es.length ≤ u.mem 141 →
  (∀ i o, es[i]? = some o → Record s i u.mem o) →
  ∃ v : NatState, v.input = u.input ∧ v.output = u.output ∧
    v.mem 50 = es.length ∧ v.mem 131 = T.length ∧ wordsAt v.mem 160 T ∧
    (∀ j, replayFrame s j → v.mem j = u.mem j) ∧
    ∀ n w, BEval R replayLoop v n w → ∃ m, BEval R replayLoop (replayInitial u) m w

private theorem replayTest {R s : ℕ} {u : NatState}
    (hR : 200+24*s < R) (h50 : u.mem 50 ≤ 4*s) (h141 : u.mem 141 ≤ 4*s) :
    (reg 50).small R u.mem ∧ (Expr.load 141).small R u.mem :=
  ⟨⟨Or.inl (show 50 < 64 by decide),show u.mem 50 < R by omega⟩,
    show 141 < R by omega, Or.inr (show 128 ≤ 141 by decide), show u.mem 141 < R by omega⟩

private theorem replayAdvance (he : EditSpec) {R s : ℕ} {u : NatState} {es : List Op}
    {T : List ℕ} {o : Op} (hR : 200+24*s < R) (hs : u.mem 129 = s) (hcount : u.mem 141 ≤ 4*s)
    (hh : History R es T) (ih : replayPrefix R s u es T)
    (hop : (∃ p x, o = .ins p x ∧ p ≤ T.length ∧ x < R) ∨ (∃ p, o = .del p ∧ p < T.length)) :
    replayPrefix R s u (es ++ [o]) (o.apply T) := by
  intro hi hlog
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  obtain ⟨v,hvin,hvout,h50,h131,hw,hframe,hcont⟩ := ih (by omega) (by
    intro i e he'
    apply hlog i e
    have hlt : i < es.length := (List.getElem?_eq_some_iff.mp he').choose
    rw [List.getElem?_append_left hlt, he'])
  have hvs : v.mem 129 = s := (hframe 129 (by unfold replayFrame; omega)).trans hs
  have hvcount : v.mem 141 = u.mem 141 := hframe 141 (by unfold replayFrame; omega)
  have hrec : Record s es.length u.mem o :=
    hlog es.length o (by simp)
  let b := recordBase s + 3*es.length
  have hb : 200 + 8*s ≤ b := by unfold b recordBase; omega
  have h0 := hframe b (by unfold replayFrame; omega)
  have h1 := hframe (b+1) (by unfold replayFrame; omega)
  have h2 := hframe (b+2) (by unfold replayFrame; omega)
  have hready : replayReady R T o (u.mem b) (u.mem (b+1)) (u.mem (b+2)) := by
    rcases hop with ⟨p,x,rfl,hp,hx⟩ | ⟨p,rfl,hp⟩
    · change u.mem b = 0 ∧ u.mem (b+1) = p ∧ u.mem (b+2) = x at hrec
      rw [hrec.1,hrec.2.1,hrec.2.2]
      exact Or.inl ⟨rfl,rfl,hp,hx⟩
    · change u.mem b = 1 ∧ u.mem (b+1) = p ∧ u.mem (b+2) = 0 at hrec
      rw [hrec.1,hrec.2.1,hrec.2.2]
      exact Or.inr ⟨rfl,rfl,hp,rfl⟩
  obtain ⟨hlen,hxs⟩ := replayFacts hh
  obtain ⟨n,w,hitem,hwin,hwout,hw50,hw131,hww,hwf⟩ :=
    replayOne he hR (by omega : es.length < 4*s) hvs h50 hlen h131 hw hxs h0 h1 h2 hready
  refine ⟨w,hwin.trans hvin,hwout.trans hvout,by simpa using hw50,hw131,hww,
    fun j hj => (hwf j hj).trans (hframe j hj),?_⟩
  intro m z hz
  have hok := replayTest (u:=v) hR (by omega) (by omega)
  have hlt : v.mem 50 < v.mem 141 := by omega
  exact hcont _ z (.more hok hlt hitem hz)

private theorem replayWalk (he : EditSpec) {R s : ℕ} {u : NatState} {es : List Op}
    {T : List ℕ} (hR : 200+24*s < R) (hs : u.mem 129 = s) (hcount : u.mem 141 ≤ 4*s)
    (hh : History R es T) : replayPrefix R s u es T := by
  induction hh with
  | empty =>
    intro _ _
    refine ⟨replayInitial u,rfl,rfl,?_,?_,?_,?_,fun n _ h => ⟨n,h⟩⟩
    · simp [replayInitial, NatState.put]
    · simp [replayInitial, NatState.put]
    · intro j hj
      simp at hj
    · rintro j ⟨_,_,_,_,h50,h131,_⟩
      simp [replayInitial, NatState.put, h50, h131]
  | ins hh hp hx ih =>
    exact replayAdvance he hR hs hcount hh ih (Or.inl ⟨_,_,rfl,hp,hx⟩)
  | del hh hp ih =>
    exact replayAdvance he hR hs hcount hh ih (Or.inr ⟨_,rfl,hp⟩)

theorem replayCorrect (he : EditSpec) : ReplaySpec := by
  refine ⟨replayRoom he, ?_⟩
  intro R s es T u hR hlen hh hlog
  obtain ⟨hs,hcount,hrec⟩ := hlog
  obtain ⟨v,hvin,hvout,h50,h131,hw,hframe,hcont⟩ :=
    replayWalk he hR hs (by omega) hh hcount.ge hrec
  have hvcount : v.mem 141 = u.mem 141 := hframe 141 (by unfold replayFrame; omega)
  have hok := replayTest (u:=v) hR (by omega) (by omega)
  have hstop : BEval R replayLoop v 1 v :=
    .stop hok (show v.mem 141 ≤ v.mem 50 by omega)
  obtain ⟨n,hrun⟩ := hcont 1 v hstop
  have hinit : BEval R (.store 131 0) u 1 (u.put 131 0) :=
    .store (show 131 < R by omega) (Or.inr (show 128 ≤ 131 by decide)) (show 0 < R by omega)
  have hzero : BEval R (.set 50 0) (u.put 131 0) 1 (replayInitial u) :=
    .set (show 0 < R by omega)
  refine ⟨_,v,.seq hinit (.seq hzero hrun),hvin,hvout,h131,hw,?_⟩
  intro j hj
  apply hframe
  unfold replayFrame
  omega

end DynApproxIdx.Main.ReplayArray

open DynApproxIdx.Main.ReplayArray

theorem solution : ReplayArray.ReplaySpec := by
  exact replayCorrect editCorrect
