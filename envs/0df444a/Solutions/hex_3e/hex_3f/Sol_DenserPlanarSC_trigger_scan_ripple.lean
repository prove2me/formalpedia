-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_ripple
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:10:29.065053+00:00
-- url     : https://prove2.me/submissions/03eec4e6-7aca-4cb1-9335-a057d1bd714b

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}

private abbrev Mode (w : ℕ) := Option (Fin w)
private abbrev Circ (w : ℕ) := List (RGate w)
private def ena (m : Mode w) (s : W w) : Bool :=
  match m with
  | none => true
  | some c => s c
private def free (m : Mode w) (i : Fin w) := m ≠ some i
private def pulse (m : Mode w) (k : Bool) (x : Fin w) : Circ w :=
  if k then match m with
  | none => [.not x]
  | some c => [.cnot c x]
  else []

@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
@[simp] private lemma pulseCost (m : Mode w) (k : Bool) (x : Fin w) :
    toffoliCount (pulse m k x) = 0 := by cases k <;> cases m <;> rfl

private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _
private lemma enaXor {m : Mode w} {i : Fin w} (h : free m i) (s : W w) (b : Bool) :
    ena m (xorWire s i b) = ena m s := by
  cases m with
  | none => rfl
  | some c =>
    exact xorAway s b (show c ≠ i by simpa [free] using h)

private lemma pulseRun (m : Mode w) (k : Bool) (x : Fin w)
    (h : k = true → free m x) (s : W w) :
    evalCircuit (pulse m k x) s = some (xorWire s x (k && ena m s)) := by
  cases k with
  | false => simp [pulse,evalCircuit,xorWire]
  | true =>
    cases m with
    | none => rfl
    | some c =>
      have hn : c ≠ x := by simpa [free] using h
      simp [pulse,evalCircuit,RGate.apply,ena,hn]

private def maj (a b c : Bool) := ((a ^^ c) && (b ^^ c)) ^^ c

private structure Safe (m : Mode w) (k : Bool) (x r t : Fin w) : Prop where
  xr : x ≠ r
  xt : x ≠ t
  rt : r ≠ t
  fx : free m x
  fr : k = true → free m r
  ft : free m t

private def mask (m : Mode w) (k : Bool) (x r : Fin w) :=
  pulse m k x ++ pulse m k r
private def masked (s : W w) (x r : Fin w) (b : Bool) :=
  xorWire (xorWire s x b) r b

private lemma maskRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (mask m k x r) s = some (masked s x r (k && ena m s)) := by
  have H := chain (pulseRun m k x (fun _ => h.fx) s) (pulseRun m k r h.fr _)
  rw [enaXor h.fx] at H
  exact H

private lemma maskedEna {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (b : Bool) :
    (k && ena m (masked s x r b)) = (k && ena m s) := by
  by_cases hk : k = true
  · rw [masked,enaXor (h.fr hk),enaXor h.fx]
  · simp [hk]

private lemma undoMask {x r t : Fin w} (hxr : x ≠ r) (hxt : x ≠ t) (hrt : r ≠ t)
    (s : W w) (b z : Bool) :
    masked (xorWire (masked s x r b) t z) x r b = xorWire s t z := by
  funext i
  by_cases hi : i = x
  · subst i; simp [masked,xorAway _ _ hxr,xorAway _ _ hxt]
  by_cases hj : i = r
  · subst i; simp [masked,xorAway _ _ (Ne.symm hxr),xorAway _ _ hrt]
  by_cases ht : i = t
  · subst i; simp [masked,xorAway _ _ hi,xorAway _ _ hj]
  simp [masked,xorAway _ _ hi,xorAway _ _ hj,xorAway _ _ ht]

private def core (undo : Bool) (m : Mode w) (k : Bool) (x r t : Fin w) : Circ w :=
  mask m k x r ++ [if undo then .andUncompute x r t else .toffoli x r t] ++ mask m k x r

private def prodBit (a b c : Bool) := (a ^^ c) && (b ^^ c)
private lemma coreRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (undo : Bool) (s : W w)
    (hu : undo = true → s t = prodBit (s x) (s r) (k && ena m s)) :
    evalCircuit (core undo m k x r t) s =
      some (xorWire s t (prodBit (s x) (s r) (k && ena m s))) := by
  let b := k && ena m s
  let z := prodBit (s x) (s r) b
  let u := masked s x r b
  have hp : (u x && u r) = z := by
    simp [u,masked,z,prodBit,xorAway _ _ h.xr,xorAway _ _ (Ne.symm h.xr)]
  have ht : u t = s t := by
    simp [u,masked,xorAway _ _ (Ne.symm h.xt),xorAway _ _ (Ne.symm h.rt)]
  have mid : evalCircuit [if undo then RGate.andUncompute x r t else .toffoli x r t] u =
      some (xorWire u t z) := by
    cases undo with
    | false => simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp]
    | true =>
      have hz : u t = z := ht.trans (hu rfl)
      simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp,hz,xorWire]
  have back := maskRun h (xorWire u t z)
  rw [enaXor h.ft,show (k && ena m u) = b from maskedEna h s b] at back
  have H := chain (chain (maskRun h s) mid) back
  rw [show masked (xorWire u t z) x r b = xorWire s t z from undoMask h.xr h.xt h.rt s b z] at H
  exact H

private def forward (m : Mode w) (k : Bool) (x r t : Fin w) :=
  core false m k x r t ++ pulse m k t
private def eraseCarry (m : Mode w) (k : Bool) (x r t : Fin w) :=
  pulse m k t ++ core true m k x r t

@[simp] private lemma maskCost (m : Mode w) (k : Bool) (x r : Fin w) :
    toffoliCount (mask m k x r) = 0 := by simp [mask]
@[simp] private lemma forwardCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (forward m k x r t) = 1 := by
  rw [forward,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
@[simp] private lemma eraseCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (eraseCarry m k x r t) = 0 := by
  rw [eraseCarry,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
private lemma forwardRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (forward m k x r t) s = some (xorWire s t (maj (s x) (s r) (k && ena m s))) := by
  have H := chain (coreRun h false s (by simp)) (pulseRun m k t (fun _ => h.ft) _)
  rw [enaXor h.ft] at H
  simpa [forward,xorWire,Bool.xor_assoc,maj,prodBit] using H

private lemma eraseRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (ht : s t = maj (s x) (s r) (k && ena m s)) :
    evalCircuit (eraseCarry m k x r t) s = some (Function.update s t false) := by
  let u := xorWire s t (k && ena m s)
  have hu : u t = prodBit (u x) (u r) (k && ena m u) := by
    unfold u
    rw [xorAt,xorAway _ _ h.xt,xorAway _ _ h.rt,enaXor h.ft,ht]
    simp [maj,prodBit]
  have H := coreRun h true u (fun _ => hu)
  rw [← hu] at H
  have eq : xorWire u t (u t) = Function.update s t false := by simp [xorWire,u]
  rw [eq] at H
  exact chain (pulseRun m k t (fun _ => h.ft) s) H
private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

private def Avoid (e : Fin w) (C : Circ w) := ∀ g ∈ C, dest g ≠ e
private lemma cat {e : Fin w} {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) :
    Avoid e (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

private abbrev Scan := ∀ n : ℕ, W n → Bool → W n → W n
private def Law (F : Scan) :=
  ∀ (n : ℕ) (m x : W (n+1)) (r : Bool),
    F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
      (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))

private def want (F : Scan) (m : W n) (b r : Bool) (x : W n) : W n :=
  if b then F n m r x else x

private lemma idle (F : Scan) (h : Law F) (m x : W n) (r : Bool)
    (hz : ∀ i, m i = false) : F n m r x = x := by
  induction n generalizing r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [h,ih (Fin.tail m) (Fin.tail x) _ (fun i => hz i.succ)]
    simp [hz]

private lemma low (F : Scan) (h : Law F) (m x : W (n+1)) (b r : Bool)
    (hr : r = true → b = true) :
    want F m b r x 0 = (x 0 ^^ (m 0 && r)) := by
  cases b with
  | false => cases r <;> simp_all [want]
  | true => unfold want; rw [if_pos rfl,h,Fin.cons_zero]

private lemma high (F : Scan) (h : Law F) (m x : W (n+1)) (b r : Bool) (i : Fin n) :
    want F m b r x i.succ =
      want F (Fin.tail m) b (maj (x 0) r ((!m 0) && b)) (Fin.tail x) i := by
  cases b with
  | false => rfl
  | true =>
    simp only [want,if_true]
    rw [h,Fin.cons_succ]
    cases m 0 <;> cases x 0 <;> cases r <;> rfl

private lemma stepValid (x r b k : Bool) (hr : r = true → b = true) :
    maj x r (k && b) = true → b = true := by
  cases b <;> cases r <;> simp_all [maj]

private lemma noPulse {e x : Fin w} (k : Bool) (h : free (some e) x) :
    Avoid e (pulse (some e) k x) := by
  cases k <;> simp_all [Avoid,pulse,free,dest,ne_comm]

private lemma noCarry {e x r t : Fin w} {k : Bool} (s : Safe (some e) k x r t)
    (hr : free (some e) r) :
    Avoid e (forward (some e) k x r t) ∧ Avoid e (eraseCarry (some e) k x r t) := by
  have hm : Avoid e (mask (some e) k x r) := cat (noPulse _ s.fx) (noPulse _ hr)
  have ht : t ≠ e := by simpa [free,ne_comm] using s.ft
  have hc (b : Bool) : Avoid e (core b (some e) k x r t) := by
    apply cat _ hm
    apply cat hm
    cases b <;> simp [Avoid,dest,ht]
  exact ⟨cat (hc false) (noPulse _ s.ft),cat (noPulse _ s.ft) (hc true)⟩

private structure Valid {k : ℕ} (e r : Fin w) (x : Fin n → Fin w) (p : Fin k → Fin w) : Prop where
  xi : Function.Injective x
  pi : Function.Injective p
  xr : ∀ i, x i ≠ r
  pr : ∀ i, p i ≠ r
  xp : ∀ i j, x i ≠ p j
  fx : ∀ i, free (some e) (x i)
  fp : ∀ j, free (some e) (p j)
  fr : free (some e) r

private def Works {k : ℕ} (F : Scan) (m : W n) (e r : Fin w) (x : Fin n → Fin w)
    (p : Fin k → Fin w) (C : Circ w) :=
  ∀ s : W w, (∀ j, s (p j) = false) → (s r = true → s e = true) →
    ∃ u : W w, evalCircuit C s = some u ∧
      (∀ i, u (x i) = want F m (s e) (s r) (s ∘ x) i) ∧
      ∀ j, (∀ i, j ≠ x i) → u j = s j

private lemma build (F : Scan) (law : Law F) (n : ℕ) (m : W (n+1)) (j : Fin (n+1))
    (last : ∀ i, j < i → m i = false)
    (e r : Fin w) (x : Fin (n+1) → Fin w) (p : Fin j.val → Fin w)
    (h : Valid e r x p) :
    ∃ C : Circ w, toffoliCount C = j.val ∧ Avoid e C ∧ Works F m e r x p C := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨pulse (some r) (m 0) (x 0),pulseCost _ _ _,?_,?_⟩
      · have xe : x 0 ≠ e := by simpa [free,ne_comm] using h.fx 0
        cases m 0 <;> simp [pulse,Avoid,dest,xe]
      intro s _ hr
      have hrx : free (some r) (x 0) := by simpa [free,ne_comm] using h.xr 0
      refine ⟨_,pulseRun (some r) (m 0) (x 0) (fun _ => hrx) s,?_,fun j hj => xorAway _ _ (hj 0)⟩
      intro i
      cases i using Fin.cases with
      | zero => rw [xorAt,low F law _ _ _ _ hr]; rfl
      | succ i =>
        rw [xorAway _ _ (h.xi.ne (Fin.succ_ne_zero i)),high F law]
        unfold want
        rw [idle F law (Fin.tail m) _ _ (fun k => last k.succ (Fin.succ_pos _))]
        simp [Fin.tail]
    | succ j =>
      cases n with
      | zero => exact Fin.elim0 j
      | succ n =>
        let _ : NeZero j.succ.val := ⟨Nat.succ_ne_zero _⟩
        let k := !(m 0)
        let X := fun i : Fin (n+1) => x i.succ
        let P := fun i : Fin j.val => p i.succ
        have h' : Valid e (p 0) X P := by
          exact ⟨fun _ _ hh => Fin.succ_injective _ (h.xi hh),
            fun _ _ hh => Fin.succ_injective _ (h.pi hh),fun i => h.xp _ _,
            fun i => h.pi.ne (Fin.succ_ne_zero i),fun i l => h.xp _ _,
            fun i => h.fx _,fun l => h.fp _,h.fp _⟩
        obtain ⟨L,hl,noL,recL⟩ := ih n (Nat.lt_succ_self n) (Fin.tail m) j
          (fun i hi => last i.succ (Fin.succ_lt_succ_iff.mpr hi)) (p 0) X P h'
        have safe : Safe (some e) k (x 0) r (p 0) :=
          ⟨h.xr _,h.xp _ _,Ne.symm (h.pr _),h.fx _,fun _ => h.fr,h.fp _⟩
        obtain ⟨af,ab⟩ := noCarry safe h.fr
        have xe : x 0 ≠ e := by simpa [free,ne_comm] using h.fx 0
        have ax : Avoid e (pulse (some r) (m 0) (x 0)) := by
          cases m 0 <;> simp [pulse,Avoid,dest,xe]
        refine ⟨_,?_,cat (cat (cat af noL) ab) ax,?_⟩
        · simp [hl,Nat.add_comm]
        intro s hs hr
        let B := maj (s (x 0)) (s r) (k && s e)
        let u := xorWire s (p 0) B
        have ut : u (p 0) = B := by simp [u,hs]
        have uo (l) (hj : l ≠ p 0) : u l = s l := xorAway _ _ hj
        have ep : e ≠ p 0 := by simpa [free] using h.fp 0
        have clean (i : Fin j.val) : u (P i) = false := by
          unfold P; rw [uo _ (h.pi.ne (Fin.succ_ne_zero i)),hs]
        obtain ⟨v,hv,hi,rest⟩ := recL u clean (by rw [ut,uo _ ep]; exact stepValid _ _ _ _ hr)
        have unchanged (l : Fin w) (hj : ∀ i, l ≠ X i) (hj' : l ≠ p 0) :
            v l = s l := (rest l hj).trans (uo l hj')
        have vx := unchanged (x 0) (fun i => h.xi.ne (Ne.symm (Fin.succ_ne_zero i))) (h.xp _ _)
        have vr := unchanged r (fun i => Ne.symm (h.xr _)) (Ne.symm (h.pr _))
        have vt : v (p 0) = B := (rest _ (fun i => Ne.symm (h.xp _ _))).trans ut
        have ve := unchanged e (fun i => by simpa [free,X] using h.fx i.succ) ep
        let q := Function.update v (p 0) false
        have erase : evalCircuit (eraseCarry (some e) k (x 0) r (p 0)) v = some q :=
          eraseRun safe v (by simp only [ena,vx,vr,ve]; exact vt)
        have qo (l) (hj : l ≠ p 0) : q l = v l := Function.update_of_ne hj _ _
        have hrx : free (some r) (x 0) := by simpa [free,ne_comm] using h.xr 0
        refine ⟨_,chain (chain (chain (forwardRun safe s) hv) erase)
          (pulseRun (some r) (m 0) (x 0) (fun _ => hrx) q),?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero =>
            simp only [ena,xorAt,qo _ (h.xp _ _),qo _ (Ne.symm (h.pr _)),vx,vr,low F law _ _ _ _ hr]
            rfl
          | succ i =>
            have xx : u ∘ X = Fin.tail (s ∘ x) := funext fun l => uo _ (h.xp _ _)
            rw [xorAway _ _ (h.xi.ne (Fin.succ_ne_zero i)),qo _ (h.xp _ _),high F law]
            have H := hi i
            rw [xx,uo _ ep,ut] at H
            exact H
        · intro l hj
          rw [xorAway _ _ (hj 0)]
          by_cases h0 : l = p 0
          · subst l; simp [q,hs]
          rw [qo l h0]
          exact unchanged _ (fun i => hj i.succ) h0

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

private def scanMap : Scan
  | 0 => fun _ _ x => x
  | n+1 => fun m r x => Fin.cons (x 0 ^^ (m 0 && r))
      (scanMap n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))

theorem solution :
    ∃ F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool,
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
    (∀ i : Fin n, j < i → m i = false) →
    ∃ C : List (RGate (n+2+(j.val+1)+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := j.val+1) (e := 0) C (fun _ => True)
        (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
          (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
           else Fin.tail (Fin.tail v)))) ∧
      toffoliCount C = j.val+1 := by
  let F := scanMap
  have law : Law F := by intro n m x r; rfl
  refine ⟨F,law,?_⟩
  intro n m j _ last
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let a := j.val+1
    let e := dat a (0 : Fin (n+3))
    let t := dat a (0 : Fin (n+2)).succ
    let x := fun i : Fin (n+1) => dat a i.succ.succ
    let r := anc (n+3) (0 : Fin (j.val+1))
    let p := fun i : Fin j.val => anc (n+3) i.succ
    have ex (i) : e ≠ x i := (datInj a).ne (Ne.symm (Fin.succ_ne_zero _))
    have tx (i) : t ≠ x i := (datInj a).ne ((Fin.succ_injective _).ne
      (Ne.symm (Fin.succ_ne_zero _)))
    have ep (i) : e ≠ p i := different _ _
    have er : e ≠ r := different _ _
    have et : e ≠ t := (datInj a).ne (Ne.symm (Fin.succ_ne_zero _))
    have tr : t ≠ r := different _ _
    have hx : Valid e r x p := by
      refine ⟨?_,?_,fun i => different _ _,fun i => (ancInj _).ne (Fin.succ_ne_zero i),
        fun i k => different _ _,fun i => ?_,fun i => ?_,?_⟩
      · exact fun i k h => Fin.succ_injective _ (Fin.succ_injective _ (datInj a h))
      · exact fun i k h => Fin.succ_injective _ (ancInj _ h)
      · simpa [free] using ex i
      · simpa [free] using ep i
      · simpa [free] using er
    obtain ⟨C,hc,noC,run⟩ := build F law _ m j last e r x p hx
    refine ⟨([.toffoli e t r] ++ C) ++ [.andUncompute e t r],?_,?_,?_⟩
    · have A : Avoid e [.toffoli e t r] := by simp [Avoid,dest,Ne.symm er]
      have B : Avoid e [.andUncompute e t r] := by simp [Avoid,dest,Ne.symm er]
      intro g hg
      have h := cat (cat A noC) B g hg
      cases g <;> exact h
    · intro v _ δ
      let s := start a v δ
      let u := xorWire s r (s e && s t)
      have ur : u r = (s e && s t) := by simp [u,s,r]
      have ue : u e = s e := xorAway _ _ er
      have ut : u t = s t := xorAway _ _ tr
      have first : evalCircuit [.toffoli e t r] s = some u := by
        simp [evalCircuit,RGate.apply,et,er,tr,u]
      obtain ⟨z,hw,hi,ho⟩ := run u (fun i =>
        (xorAway s _ (hx.pr i)).trans (getAnc v δ i.succ)) (by rw [ur,ue]; simp; tauto)
      have ze := (ho e ex).trans ue
      have zt := (ho t tx).trans ut
      have zr := (ho r (fun i => Ne.symm (hx.xr i))).trans ur
      have back : evalCircuit [.andUncompute e t r] z = some (Function.update z r false) := by
        simp [evalCircuit,RGate.apply,et,er,tr,ze,zt,zr]
      have xx : u ∘ x = Fin.tail (Fin.tail v) := funext fun i =>
        (xorAway s _ (hx.xr i)).trans (getData a v δ _)
      dsimp only
      refine (chain (chain first hw) back).trans (congrArg some
        (finishState (d := n+3) (a := a) _ δ _ ?_ ?_))
      · intro i
        cases i using Fin.cases with
        | zero =>
          rw [Function.update_of_ne er,ze,Fin.cons_zero]
          exact getData _ _ _ _
        | succ i =>
          rw [Fin.cons_succ]
          cases i using Fin.cases with
          | zero =>
            rw [Function.update_of_ne tr,zt,Fin.cons_zero]
            exact getData _ _ _ _
          | succ i =>
            rw [Function.update_of_ne (hx.xr i),hi,xx,ue,ur,Fin.cons_succ,
              show s e = v 0 from getData a v δ _,show s t = Fin.tail v 0 from getData a v δ _]
            cases v 0 <;> simp [want]
      · intro i
        cases i using Fin.cases with
        | zero => exact Function.update_self _ _ _
        | succ i =>
          rw [Function.update_of_ne (hx.pr i),ho _ (fun l => Ne.symm (hx.xp l i))]
          exact (xorAway s _ (hx.pr i)).trans (getAnc v δ i.succ)
    · rw [countApp,countApp,hc,show toffoliCount [.toffoli e t r] = 1 by rfl,
        show toffoliCount [.andUncompute e t r] = 0 by rfl]
      omega
