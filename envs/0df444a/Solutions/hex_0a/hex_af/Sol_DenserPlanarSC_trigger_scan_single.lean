-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_single
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:23:30.335092+00:00
-- url     : https://prove2.me/submissions/c75a4c84-9a12-4174-aab0-ebd4af41e746

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
private abbrev Circ (w : ℕ) := List (RGate w)
@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _

private def dat (a : ℕ) (i : Fin n) : Fin (n+a+0) := (i.castAdd a).castAdd 0
private def anc (d : ℕ) {a : ℕ} (j : Fin a) : Fin (d+a+0) := (Fin.natAdd d j).castAdd 0

variable {a d : ℕ}
private lemma datInj (a : ℕ) : Function.Injective (dat (n := n) a) := by
  intro i j he
  have H := congrArg Fin.val he
  exact Fin.ext H
private lemma ancInj (d : ℕ) : Function.Injective (anc (a := a) d) := by
  intro i j he
  apply Fin.ext
  simpa [anc] using congrArg Fin.val he
private lemma different (i : Fin d) (j : Fin a) : dat a i ≠ anc d j := by
  intro he
  have h := congrArg Fin.val he
  simp [dat,anc] at h
  omega

private def start (a : ℕ) (v : W d) (δ : W 0) :=
  layout v (fun _ : Fin a => false) δ
@[simp] private lemma getData (a : ℕ) (v : W d) (δ : W 0) (i : Fin d) :
    start a v δ (dat a i) = v i := by
  simp only [start,layout,dat,Fin.append_left]
@[simp] private lemma getAnc (v : W d) (δ : W 0) (i : Fin a) :
    start a v δ (anc d i) = false := by
  simp only [start,layout,anc,Fin.append_left,Fin.append_right]
private lemma finishState (v : W d) (δ : W 0) (s : W (d+a+0))
    (hd : ∀ i, s (dat a i) = v i) (ha : ∀ j : Fin a, s (anc d j) = false) :
    s = start a v δ := by
  funext j
  refine Fin.addCases (m := d+a) (n := 0) (fun i => ?_) (fun z => Fin.elim0 z) j
  cases i using Fin.addCases with
  | left i => exact (hd i).trans (getData a v δ i).symm
  | right i => exact (ha i).trans (getAnc v δ i).symm

private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

private def Avoid (e : Fin w) (C : Circ w) := ∀ g ∈ C, dest g ≠ e
private lemma cat {e : Fin w} {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) :
    Avoid e (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

private def gateOR (a b p : Fin w) : Circ w := [.cnot a p,.cnot b p,.toffoli a b p]
private lemma runOR {a b p : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p) (s : W w) :
    evalCircuit (gateOR a b p) s = some (xorWire s p (s a || s b)) := by
  simp [evalCircuit,gateOR,RGate.apply,ab,ap,bp,xorWire]
  cases s a <;> cases s b <;> simp
private lemma noOR {a b p e : Fin w} (h : p ≠ e) : Avoid e (gateOR a b p) := by
  simp [Avoid,gateOR,dest,h]

private lemma undoXor (s : W w) (p t : Fin w) (h : p ≠ t) (b v : Bool) :
    xorWire (xorWire (xorWire s p b) t v) p b = xorWire s t v := by
  funext j
  by_cases hj : j = p
  · subst j; rw [xorAt,xorAway _ _ h,xorAt,xorAway _ _ h]; simp
  · rw [xorAway _ _ hj]
    simp [xorWire,Function.update_apply,hj,Ne.symm h]

private lemma undoOR {a b p t : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p)
    (at' : a ≠ t) (bt : b ≠ t) (pt : p ≠ t) (s : W w) (v : Bool) :
    evalCircuit (gateOR a b p) (xorWire (xorWire s p (s a || s b)) t v) =
    some (xorWire s t v) := by
  rw [runOR ab ap bp,xorAway _ _ at',xorAway _ _ bt,xorAway _ _ ap,xorAway _ _ bp,undoXor _ _ _ pt]

private def Ready (xs : List (Fin w)) (p q e : Fin w) : Prop :=
  xs.Nodup ∧ p ∉ xs ∧ q ∉ xs ∧ e ∉ xs ∧ p ≠ q ∧ p ≠ e ∧ q ≠ e
private def Result (xs : List (Fin w)) (p q e : Fin w) (C D : Circ w) :=
  Avoid e C ∧ Avoid e D ∧ toffoliCount C ≤ xs.length - 1 ∧ toffoliCount D ≤ xs.length - 1 ∧
  ∀ s : W w, ∃ u : W w, evalCircuit C s = some u ∧
    (s p = false → s q = false → u p = xs.any s) ∧
    ∀ t, t ∉ xs → t ≠ p → t ≠ q →
      u t = s t ∧ ∀ b, evalCircuit D (xorWire u t b) = some (xorWire s t b)

private lemma makeOR (xs : List (Fin w)) (p q e : Fin w) (h : Ready xs p q e) :
    ∃ C D, Result xs p q e C D := by
  obtain ⟨hn,hp,hq,he,pq,pe,qe⟩ := h
  match heq : xs with
  | [] =>
    refine ⟨[],[],by simp [Avoid],by simp [Avoid],le_rfl,le_rfl,fun s =>
      ⟨s,rfl,by intro h _; exact h,fun _ _ _ _ => ⟨rfl,fun _ => rfl⟩⟩⟩
  | [a] =>
    have ap : a ≠ p := by simp at hp; exact Ne.symm hp
    have hc : Avoid e [.cnot a p] := by simp [Avoid,dest,pe]
    have run (s : W w) : evalCircuit [.cnot a p] s = some (xorWire s p (s a)) := by
      simp [evalCircuit,RGate.apply,ap]
    refine ⟨_,_,hc,hc,le_rfl,le_rfl,fun s => ⟨_,run s,by intro h _; simp [h],?_⟩⟩
    intro t ht tp _
    have hat : a ≠ t := by simp at ht; exact Ne.symm ht
    refine ⟨xorAway _ _ tp,fun v => ?_⟩
    rw [run,xorAway _ _ hat,xorAway _ _ ap,undoXor _ _ _ (Ne.symm tp)]
  | [a,b] =>
    simp at hn hp
    have ap := Ne.symm hp.1
    have bp := Ne.symm hp.2
    refine ⟨gateOR a b p,gateOR a b p,noOR pe,noOR pe,le_rfl,le_rfl,fun s =>
      ⟨_,runOR hn ap bp s,by intro h _; simp [h],?_⟩⟩
    intro t ht tp _
    simp at ht
    exact ⟨xorAway _ _ tp,undoOR hn ap bp (Ne.symm ht.1) (Ne.symm ht.2) (Ne.symm tp) s⟩
  | a::b::c::ys =>
    let zs := c::ys
    have hh : a ≠ b ∧ a ∉ zs ∧ b ∉ zs ∧ zs.Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      simp only [zs,List.mem_cons,not_or,List.nodup_cons]
      tauto
    have ev (i : Fin w) (hi : i ∉ a::b::c::ys) : i ≠ a ∧ i ≠ b ∧ i ∉ zs := by
      simp only [List.mem_cons,not_or] at hi
      exact ⟨hi.1,hi.2.1,by simpa [zs] using hi.2.2⟩
    obtain ⟨pa,pb,pz⟩ := ev p hp
    obtain ⟨qa,qb,qz⟩ := ev q hq
    obtain ⟨ea,eb,ez⟩ := ev e he
    obtain ⟨ab,az,bz,nz⟩ := hh
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeOR zs a b e
      ⟨nz,az,bz,ez,ab,Ne.symm ea,Ne.symm eb⟩
    refine ⟨(gateOR a b q ++ C) ++ gateOR q a p, (gateOR q a p ++ D) ++ gateOR a b q,
      cat (cat (noOR qe) hc) (noOR pe),cat (cat (noOR pe) hd) (noOR qe),?_,?_,?_⟩
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; simp [zs] at tc; omega
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; simp [zs] at td; omega
    intro s
    let v := xorWire s q (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    have uq := (off q qz qa qb).1
    have up := (off p pz pa pb).1
    refine ⟨_,chain (chain (runOR ab (Ne.symm qa) (Ne.symm qb) s) hu)
      (runOR qa (Ne.symm pq) (Ne.symm pa) u),?_,?_⟩
    · intro sp sq
      have hx : zs.any v = zs.any s := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        apply exists_congr
        intro i
        by_cases hi : i ∈ zs
        · rw [show v i = s i from xorAway s _ (fun h => qz (h ▸ hi))]
        · simp [hi]
      have hq' : u q = (s a || s b) := by rw [uq]; simp [v,sq]
      have hp' : u p = false := by rw [up]; exact (xorAway _ _ pq).trans sp
      rw [xorAt,hq',hp']
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      rw [hit ((xorAway s _ (Ne.symm qa)).trans ha) ((xorAway s _ (Ne.symm qb)).trans hb),hx]
      simp [ha,hb,zs]
    · intro t ht tp tq
      obtain ⟨ta,tb,tz⟩ := ev t ht
      obtain ⟨ut,back⟩ := off t tz ta tb
      refine ⟨(xorAway _ _ tp).trans (ut.trans (xorAway _ _ tq)),fun r => ?_⟩
      exact chain (chain (undoOR qa (Ne.symm pq) (Ne.symm pa) (Ne.symm tq)
        (Ne.symm ta) (Ne.symm tp) u r) (back r))
        (undoOR ab (Ne.symm qa) (Ne.symm qb) (Ne.symm ta) (Ne.symm tb) (Ne.symm tq) s r)
termination_by xs.length
decreasing_by simp [heq]
theorem solution (n : ℕ) (j : Fin n) :
    ∃ C : List (RGate (n+2+3+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := 3) (e := 0) C (fun _ => True)
        (fun v => xorWire v j.succ.succ (v 0 && decide
          (∃ i : Fin (n+2), 1 ≤ i.val ∧ i.val ≤ j.val+1 ∧ v i = true))) ∧
      toffoliCount C ≤ 2*j.val + 1 := by
  let e := dat 3 (0 : Fin (n+2))
  let t := dat 3 j.succ.succ
  let p := anc (n+2) (0 : Fin 3)
  let q := anc (n+2) (1 : Fin 3)
  let ix := fun i : Fin (j.val+1) => (⟨i.val+1,by omega⟩ : Fin (n+2))
  let xs := List.ofFn (fun i => dat 3 (ix i))
  have pq : p ≠ q := (ancInj (n+2)).ne (by decide : (0:Fin 3) ≠ 1)
  have pe : p ≠ e := Ne.symm (different _ _)
  have qe : q ≠ e := Ne.symm (different _ _)
  have tp : t ≠ p := different _ _
  have tq : t ≠ q := different _ _
  have te : t ≠ e := (datInj 3).ne (Fin.succ_ne_zero _)
  have ex : e ∉ xs := by
    simp only [e,xs,List.mem_ofFn,not_exists]
    intro i he
    have H := congrArg Fin.val (datInj 3 he)
    simp [ix] at H
  have tx : t ∉ xs := by
    simp only [t,xs,List.mem_ofFn,not_exists]
    intro i he
    have H := congrArg Fin.val (datInj 3 he)
    simp [ix] at H
    omega
  have hx : Ready xs p q e := by
    refine ⟨?_,?_,?_,ex,pq,pe,qe⟩
    · apply List.nodup_ofFn.mpr
      intro i k h
      have H := congrArg Fin.val (datInj 3 h)
      simp [ix] at H
      exact Fin.ext H
    · simp only [xs,List.mem_ofFn,not_exists]; intro i; exact different _ _
    · simp only [xs,List.mem_ofFn,not_exists]; intro i; exact different _ _
  obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeOR xs p q e hx
  refine ⟨(C ++ [.toffoli e p t]) ++ D,?_,?_,?_⟩
  · have hh := cat (cat hc (show Avoid e [.toffoli e p t] by simp [Avoid,dest,te])) hd
    intro g hg
    specialize hh g hg
    cases g <;> exact hh
  · intro v _ δ
    let s := start 3 v δ
    obtain ⟨u,hU,hit,off⟩ := run s
    have ue := (off e ex (Ne.symm pe) (Ne.symm qe)).1
    have up := hit (getAnc v δ _) (getAnc v δ _)
    have mid : evalCircuit [.toffoli e p t] u = some (xorWire u t (u e && u p)) := by
      simp [evalCircuit,RGate.apply,Ne.symm pe,Ne.symm te,Ne.symm tp]
    have H := chain (chain hU mid) ((off t tx tp tq).2 _)
    have ha : xs.any s = decide (∃ i : Fin (n+2), 1 ≤ i.val ∧ i.val ≤ j.val+1 ∧ v i = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,xs,List.mem_ofFn,decide_eq_true_eq]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,hi⟩
        exact ⟨ix i,by simp [ix],by simp [ix]; omega,(getData 3 v δ _).symm.trans hi⟩
      · rintro ⟨i,hi,hj,hv⟩
        let k : Fin (j.val+1) := ⟨i.val-1,by omega⟩
        have hk : ix k = i := by apply Fin.ext; simp [ix,k]; omega
        exact ⟨dat 3 i,⟨k,by rw [hk]⟩,(getData 3 v δ _).trans hv⟩
    rw [ue,up,ha,show s e = v 0 from getData 3 v δ _] at H
    dsimp only
    refine H.trans (congrArg some (finishState (d := n+2) (a := 3) _ δ _ ?_ ?_))
    · intro i
      by_cases hi : i = j.succ.succ
      · subst i; simp [t,s]
      · rw [xorAway _ _ ((datInj 3).ne hi),xorAway _ _ hi]; exact getData _ _ _ _
    · intro i
      rw [xorAway _ _ (show anc (n+2) i ≠ t from Ne.symm (different _ _))]
      exact getAnc _ _ _
  · rw [countApp,countApp,show toffoliCount [.toffoli e p t] = 1 by rfl]
    simp [xs] at tc td
    omega
