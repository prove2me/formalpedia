-- Prove2me | solution 1 for PPSLattice.pointAndPermuteGarb_uniform_runtime
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:44:02.618277+00:00
-- url     : https://prove2.me/submissions/8f5711f6-8049-433b-8e53-95ed307ef062

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
open PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

set_option maxHeartbeats 12000000
open OAI.MetricKMedian.Binary Polynomial

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] private theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] private theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice.UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
private theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
private theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

end PPSLattice.UniformCoins

open PPSLattice.UniformCoins

namespace PPSLattice.FixedTopology

@[simp] theorem run_nil (w : Str) : run w [] = w := rfl

@[simp] theorem run_cons (w : Str) (g : Gate) (gs : List Gate) :
    run w (g::gs) = run (step w g) gs := rfl

@[simp] theorem run_append (w : Str) (gs hs : List Gate) :
    run w (gs ++ hs) = run (run w gs) hs := by simp [run, List.foldl_append]

@[simp] theorem step_length (w : Str) (g : Gate) : (step w g).length = w.length+1 := by
  simp [step]

@[simp] theorem run_length (w : Str) (gs : List Gate) :
    (run w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [run_cons, ih, step_length, List.length_cons]; omega

theorem getD_step_of_lt (w : Str) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_step_end (w : Str) (g : Gate) :
    (step w g).getD w.length false = g.table (w.getD g.left false) (w.getD g.right false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem getD_run_of_lt (w : Str) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [run_cons, ih _ (by simpa using Nat.lt_succ_of_lt hi), getD_step_of_lt _ _ _ hi]

@[simp] theorem length_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    (selectSteps base ws i).length = ws.length := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih => simp [selectSteps, ih]

theorem shape_selectSteps (base : ℕ) (ws : List ℕ) (i j : Option ℕ) :
    shape (selectSteps base ws i) = shape (selectSteps base ws j) := by
  induction ws generalizing base i j with
  | nil => rfl
  | cons w ws ih =>
    change (w,base) :: shape (selectSteps (base+1) ws (advance i)) =
      (w,base) :: shape (selectSteps (base+1) ws (advance j))
    rw [ih]

private def chooseWire (w : Str) (ws : List ℕ) (i : Option ℕ) (fallback : Bool) : Bool :=
  ((i.bind (fun j => ws[j]?)).map (fun j => w.getD j false)).getD fallback

private theorem eval_selectSteps (w : Str) (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hbase : w.length = base+1) (hw : ∀ j ∈ ws, j < w.length) :
    (run w (selectSteps base ws i)).getD (base+ws.length) false =
      chooseWire w ws i (w.getD base false) := by
  induction ws generalizing base w i with
  | nil => cases i <;> simp [selectSteps, chooseWire]
  | cons j js ih =>
    let g : Gate := ⟨j, base, fun a b => if i = some 0 then a else b⟩
    have hbase' : (step w g).length = (base+1)+1 := by simp [hbase]
    have hrest (k : ℕ) (hk : k ∈ js) : k < (step w g).length := by
      simp only [step_length]
      exact Nat.lt_succ_of_lt (hw k (by simp [hk]))
    have hacc : (step w g).getD (base+1) false =
        if i = some 0 then w.getD j false else w.getD base false := by
      simpa only [hbase, g] using getD_step_end w g
    change (run (step w g) (selectSteps (base+1) js (advance i))).getD (base+(js.length+1)) false = _
    rw [show base+(js.length+1)=base+1+js.length by omega, ih _ _ _ hbase' hrest, hacc]
    cases i with
    | none => simp [chooseWire, advance]
    | some i =>
      cases i with
      | zero => simp [chooseWire, advance]
      | succ k =>
        simp only [chooseWire, advance, Option.bind_some, Nat.succ_ne_zero,
          Option.some.injEq, if_false, List.getElem?_cons_succ]
        cases hget : js[k]? with
        | none => simp
        | some l =>
          have hl : l ∈ js := List.mem_of_getElem? hget
          simpa using getD_step_of_lt w g l (hw l (by simp [hl]))

@[simp] theorem length_select (base : ℕ) (ws : List ℕ) (i : ℕ) :
    (select base ws i).length = ws.length+1 := by simp [select]

theorem shape_select (base : ℕ) (ws : List ℕ) (i j : ℕ) :
    shape (select base ws i) = shape (select base ws j) := by
  change (0,0) :: shape (selectSteps base ws (some i)) =
    (0,0) :: shape (selectSteps base ws (some j))
  rw [shape_selectSteps base ws (some i) (some j)]

/-- The selector agrees with the mission's total default-false wire lookup. -/
theorem eval_select (w : Str) (ws : List ℕ) (i : ℕ)
    (hw : ∀ j ∈ ws, j < w.length) :
    (run w (select w.length ws i)).getD (w.length+ws.length) false =
      (ws.map (fun j => w.getD j false)).getD i false := by
  let g : Gate := ⟨0,0,fun _ _ => false⟩
  have hg (j : ℕ) (hj : j ∈ ws) : j < (step w g).length := by
    simp only [step_length]
    exact Nat.lt_succ_of_lt (hw j hj)
  change (run (step w g) (selectSteps w.length ws (some i))).getD (w.length+ws.length) false = _
  rw [eval_selectSteps _ _ _ _ (step_length _ _) hg, getD_step_end]
  simp only [chooseWire, Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hi : ws[i]? with
  | none => rfl
  | some j =>
    have hj := hw j (List.mem_of_getElem? hi)
    simpa only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD] using
      getD_step_of_lt w g j hj

@[simp] theorem shape_append (gs hs : List Gate) : shape (gs ++ hs) = shape gs ++ shape hs := by
  simp [shape]

theorem read_run_of_lt (w : Str) (gs : List Gate) (ws : List ℕ)
    (h : ∀ j ∈ ws, j < w.length) : read (run w gs) ws = read w ws := by
  unfold read
  apply List.map_congr_left
  intro j hj
  exact getD_run_of_lt w gs j (h j hj)

@[simp] theorem length_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (compileGate base ws g).length = 2*(ws.length+1)+1 := by
  simp only [compileGate, List.length_append, length_select, List.length_cons, List.length_nil]
  omega

theorem shape_compileGate (base : ℕ) (ws : List ℕ) (g g' : Option (ℕ × ℕ)) :
    shape (compileGate base ws g) = shape (compileGate base ws g') := by
  unfold compileGate
  simp only [shape, List.map_append, List.map_cons, List.map_nil]
  change (shape (select base ws (g.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g.getD (0,0)).2)) ++ _ =
    (shape (select base ws (g'.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g'.getD (0,0)).2)) ++ _
  rw [shape_select base ws (g.getD (0,0)).1 (g'.getD (0,0)).1,
    shape_select (base+ws.length+1) ws (g.getD (0,0)).2 (g'.getD (0,0)).2]

theorem eval_compileGate (w : Str) (ws : List ℕ) (g : Option (ℕ × ℕ))
    (hw : ∀ j ∈ ws, j < w.length) :
    read (run w (compileGate w.length ws g)) (ws ++ [nextWire w.length ws]) =
      padStep (read w ws) g := by
  let base := w.length
  let p := g.getD (0,0)
  let wl := run w (select base ws p.1)
  let wr := run wl (select (base+ws.length+1) ws p.2)
  let l := base+ws.length
  let r := base+ws.length+1+ws.length
  let gate : Gate := ⟨l, r, fun a b => if g.isSome then !(a && b) else false⟩
  let out := run w (compileGate base ws g)
  have hwl : wl.length = base+ws.length+1 := by simp [wl, base, Nat.add_assoc]
  have hwr : wr.length = nextWire base ws := by
    simp only [wr, run_length, length_select, hwl, nextWire]
    omega
  have hout : out = step wr gate := by
    simp [out, compileGate, p, wl, wr, gate, l, r]
  have hws (j : ℕ) (hj : j ∈ ws) : j < wl.length := by
    have hj' := hw j hj
    omega
  have hl : wr.getD l false = (read w ws).getD p.1 false := by
    have hlt : l < wl.length := by omega
    have hprev : wr.getD l false = wl.getD l false :=
      getD_run_of_lt _ _ _ hlt
    rw [hprev]
    exact eval_select w ws p.1 hw
  have hr : wr.getD r false = (read w ws).getD p.2 false := by
    have hsel := eval_select wl ws p.2 hws
    rw [show wl.length+ws.length = r by omega, hwl] at hsel
    change wr.getD r false = (read wl ws).getD p.2 false at hsel
    have hread : read wl ws = read w ws := read_run_of_lt w (select base ws p.1) ws hw
    rwa [hread] at hsel
  have hnew : out.getD (nextWire base ws) false =
      if g.isSome then !((read w ws).getD p.1 false && (read w ws).getD p.2 false)
      else false := by
    rw [hout, ← hwr, getD_step_end]
    change (if g.isSome then !(wr.getD l false && wr.getD r false) else false) = _
    rw [hl, hr]
  change read out (ws ++ [nextWire base ws]) = padStep (read w ws) g
  rw [show read out (ws ++ [nextWire base ws]) =
        read out ws ++ [out.getD (nextWire base ws) false] from List.map_append,
      read_run_of_lt _ _ _ hw, hnew]
  cases g <;> rfl

theorem shape_compileGates (base : ℕ) (ws : List ℕ) (gs hs : List (Option (ℕ × ℕ)))
    (h : gs.length = hs.length) :
    (shape (compileGates base ws gs).1, (compileGates base ws gs).2) =
      (shape (compileGates base ws hs).1, (compileGates base ws hs).2) := by
  induction gs generalizing base ws hs with
  | nil => cases hs <;> simp_all
  | cons g gs ih =>
    cases hs with
    | nil => simp at h
    | cons j js =>
      let k := nextWire base ws
      have ch := ih (k+1) (ws ++ [k]) js (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      simp only [compileGates, shape_append]
      rw [shape_compileGate base ws g j, hl, hr]

@[simp] theorem compileGates_wires_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).2.length = ws.length+gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih => simp only [compileGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

theorem eval_compileGates (w : Str) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hw : ∀ j ∈ ws, j < w.length) :
    let r := compileGates w.length ws gs
    read (run w r.1) r.2 = gs.foldl padStep (read w ws) ∧
    (∀ j ∈ r.2, j < (run w r.1).length) := by
  induction gs generalizing w ws with
  | nil => simpa [compileGates] using hw
  | cons g gs ih =>
    let base := w.length
    let k := nextWire base ws
    let first := compileGate base ws g
    let w' := run w first
    have hlen : w'.length = k+1 := by
      simp only [w', first, run_length, length_compileGate, k, nextWire, base]
      omega
    have hk (j : ℕ) (hj : j ∈ ws ++ [k]) : j < w'.length := by
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · have hj' := hw j hj
        simp only [w', run_length] at *
        omega
      · omega
    have hc := ih w' (ws ++ [k]) hk
    dsimp only at hc
    rw [hlen] at hc
    have hfirst : read w' (ws ++ [k]) = padStep (read w ws) g := eval_compileGate w ws g hw
    simpa only [compileGates, run_append, List.foldl_cons, base, k, first, w', hfirst] using hc

theorem compileGates_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).1.length ≤ (2*(ws.length+gs.length+1)+1)*gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih =>
    let k := nextWire base ws
    let cap := 2*(ws.length+(g::gs).length+1)+1
    have hcap : 2*((ws++[k]).length+gs.length+1)+1 = cap := by
      simp only [List.length_append, List.length_cons, List.length_nil, cap]
      omega
    have htail := ih (k+1) (ws++[k])
    rw [hcap] at htail
    have hstep : (compileGate base ws g).length ≤ cap := by
      simp only [length_compileGate, cap]
      omega
    change ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1).length ≤
      cap*(g::gs).length
    simp only [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem shape_compileOutputs (base : ℕ) (ws js hs : List ℕ) (h : js.length = hs.length) :
    (shape (compileOutputs base ws js).1, (compileOutputs base ws js).2) =
      (shape (compileOutputs base ws hs).1, (compileOutputs base ws hs).2) := by
  induction js generalizing base hs with
  | nil => cases hs <;> simp_all
  | cons j js ih =>
    cases hs with
    | nil => simp at h
    | cons t ts =>
      let k := base+ws.length
      have ch := ih (k+1) ts (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      change (shape (select base ws j ++ (compileOutputs (k+1) ws js).1),
          k :: (compileOutputs (k+1) ws js).2) =
        (shape (select base ws t ++ (compileOutputs (k+1) ws ts).1),
          k :: (compileOutputs (k+1) ws ts).2)
      simp only [shape_append]
      rw [shape_select base ws j t, hl, hr]

@[simp] theorem compileOutputs_size (base : ℕ) (ws js : List ℕ) :
    (compileOutputs base ws js).1.length = (ws.length+1)*js.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs]
  | cons j js ih =>
    simp only [compileOutputs, List.length_append, length_select, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

theorem eval_compileOutputs (w : Str) (ws js : List ℕ) (hw : ∀ j ∈ ws, j < w.length) :
    let r := compileOutputs w.length ws js
    read (run w r.1) r.2 = js.map (fun j => (read w ws).getD j false) := by
  induction js generalizing w with
  | nil => rfl
  | cons j js ih =>
    let k := w.length+ws.length
    let first := select w.length ws j
    let w' := run w first
    let tail := compileOutputs (k+1) ws js
    have hlen : w'.length = k+1 := by simp [w', first, k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < w'.length := by
      have h := hw i hi
      omega
    have ht := ih w' hk
    dsimp only at ht
    rw [hlen, read_run_of_lt w first ws hw] at ht
    change read (run w (first ++ tail.1)) (k :: tail.2) =
      (read w ws).getD j false :: js.map (fun i => (read w ws).getD i false)
    rw [run_append]
    change (run w' tail.1).getD k false :: read (run w' tail.1) tail.2 = _
    rw [getD_run_of_lt _ _ _ (by omega), eval_select w ws j hw, ht]
    rfl

@[simp] private theorem padded_length (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

private theorem padFold_none (w : Str) (n : ℕ) :
    (List.replicate n none).foldl padStep w = w ++ List.replicate n false := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih, padStep, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem padFold_some (w : Str) (gs : List (ℕ × ℕ)) :
    (gs.map some).foldl padStep w =
      gs.foldl (fun b g => b ++ [!(b.getD g.1 false && b.getD g.2 false)]) w := by
  simp [List.foldl_map, padStep]

private theorem getD_pad_false (w : Str) (i n : ℕ) :
    (w ++ List.replicate n false).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have hi : w.length ≤ i := by omega
    have hout : w[i]? = none := List.getElem?_eq_none hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi,
      List.getElem?_replicate, hout, Option.getD_none]
    split <;> rfl

private theorem read_range (x : Str) :
    read x (List.range x.length) = x := by
  apply List.ext_getElem
  · simp [read]
  · intro i hi hj
    simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Raw NAND circuits of the same output width produce exactly the same programmable
gate topology, including their output wire indices. -/
theorem compile_sameTopology (ell s : ℕ) (C D : RestrictedDec.Circuit)
    (h : C.outs.length = D.outs.length) :
    sameTopology (compile ell s C) = sameTopology (compile ell s D) := by
  let rC := compileGates ell (List.range ell) (padded s C.gates)
  let rD := compileGates ell (List.range ell) (padded s D.gates)
  have hr := shape_compileGates ell (List.range ell) (padded s C.gates) (padded s D.gates)
    (by simp)
  have hs : shape rC.1 = shape rD.1 := congrArg Prod.fst hr
  have hw : rC.2 = rD.2 := congrArg (@Prod.snd (List (ℕ × ℕ)) (List ℕ)) hr
  have hl : rC.1.length = rD.1.length := by
    simpa [shape] using congrArg List.length hs
  let outC := compileOutputs (ell+rC.1.length) rC.2 C.outs
  let outD := compileOutputs (ell+rD.1.length) rD.2 D.outs
  have ho := shape_compileOutputs (ell+rC.1.length) rC.2 C.outs D.outs h
  rw [hl, hw] at ho
  have hoshape : shape outC.1 = shape outD.1 := by
    simpa only [outC, outD, hl, hw] using congrArg Prod.fst ho
  have hoout : outC.2 = outD.2 := by
    simpa only [outC, outD, hl, hw] using congrArg Prod.snd ho
  change (shape (rC.1 ++ outC.1),outC.2) = (shape (rD.1 ++ outD.1),outD.2)
  rw [shape_append, shape_append, hs, hoshape, hoout]

/-- Compiling to a public topology preserves the exact mission evaluator on every
well-sized input, including empty output lists and out-of-range source wire references. -/
theorem compile_eval (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hx : x.length = ell) (hsize : circSize C ≤ s) :
    read (run x (compile ell s C).1) (compile ell s C).2 = C.eval x := by
  subst ell
  let g := compileGates x.length (List.range x.length) (padded s C.gates)
  let y := run x g.1
  let outs := compileOutputs (x.length+g.1.length) g.2 C.outs
  have hg := eval_compileGates x (List.range x.length) (padded s C.gates)
    (by simp)
  change read y g.2 = (padded s C.gates).foldl padStep (read x (List.range x.length)) ∧
    (∀ j ∈ g.2, j < y.length) at hg
  have ho := eval_compileOutputs y g.2 C.outs hg.2
  dsimp only at ho
  rw [show y.length = x.length+g.1.length by simp [y]] at ho
  change read (run y outs.1) outs.2 = C.outs.map (fun j => (read y g.2).getD j false) at ho
  change read (run x (g.1 ++ outs.1)) outs.2 = _
  rw [run_append]
  change read (run y outs.1) outs.2 = _
  rw [ho, hg.1, read_range]
  have hgsize : C.gates.length ≤ s := hsize
  simp only [padded, List.take_of_length_le hgsize, List.foldl_append, padFold_some, padFold_none,
    getD_pad_false, RestrictedDec.Circuit.eval]

theorem compile_size (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length ≤ (2*(ell+s+1)+1)*s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  have hg : g.1.length ≤ (2*(ell+s+1)+1)*s := by
    simpa [g] using compileGates_size ell (List.range ell) (padded s C.gates)
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length ≤ _
  simp only [List.length_append, compileOutputs_size]
  have hlen : g.2.length = ell+s := by simp [g]
  rw [hlen]
  exact Nat.add_le_add_right hg _

theorem compile_gateCount (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length = baseGateCount ell s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let g0 := compileGates ell (List.range ell) (padded s [])
  have h : shape g.1 = shape g0.1 :=
    congrArg Prod.fst (shape_compileGates ell (List.range ell) (padded s C.gates) (padded s []) (by simp))
  have hg : g.1.length = g0.1.length := by simpa [shape] using congrArg List.length h
  have hlen : g.2.length = ell+s := by simp [g]
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length =
    (g0.1 ++ []).length + (ell+s+1)*C.outs.length
  rw [List.length_append, compileOutputs_size, hlen, hg, List.append_nil]

theorem decodeOutputWidth_garbledLength (lam ell s m : ℕ) :
    decodeOutputWidth lam ell s (garbledLength lam ell s m) = m := by
  have h : garbledLength lam ell s m =
      (lam+4*(lam+1)*baseGateCount ell s) + m*(4*(lam+1)*(ell+s+1)+1) := by
    simp only [garbledLength]
    ring
  rw [decodeOutputWidth, h, Nat.add_sub_cancel_left, Nat.mul_div_cancel]
  omega

theorem wellScoped_append (base : ℕ) (gs hs : List Gate) :
    WellScoped base (gs++hs) ↔ WellScoped base gs ∧ WellScoped (base+gs.length) hs := by
  induction gs generalizing base with
  | nil => simp [WellScoped]
  | cons g gs ih =>
    simp only [List.cons_append, WellScoped, ih, List.length_cons]
    rw [show base+1+gs.length = base+(gs.length+1) by omega]
    tauto

theorem scoped_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hw : ∀ j ∈ ws, j < base+1) :
    WellScoped (base+1) (selectSteps base ws i) := by
  induction ws generalizing base i with
  | nil => trivial
  | cons j js ih =>
    refine ⟨hw j (by simp), Nat.lt_succ_self base, ih (base+1) (advance i) ?_⟩
    intro k hk
    exact Nat.lt_succ_of_lt (hw k (by simp [hk]))

theorem scoped_select (base : ℕ) (ws : List ℕ) (i : ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (select base ws i) := by
  refine ⟨hb, hb, scoped_selectSteps base ws (some i) ?_⟩
  intro j hj
  exact Nat.lt_succ_of_lt (hw j hj)

theorem scoped_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (compileGate base ws g) := by
  simp only [compileGate, wellScoped_append, List.length_append, length_select]
  refine ⟨⟨scoped_select _ _ _ hb hw, ?_⟩, ?_⟩
  · rw [show base+(ws.length+1) = base+ws.length+1 by omega]
    apply scoped_select _ _ _ (by omega)
    intro j hj
    have h := hw j hj
    omega
  · change (base+ws.length < base+((ws.length+1)+(ws.length+1))) ∧
      (base+ws.length+1+ws.length < base+((ws.length+1)+(ws.length+1))) ∧ True
    exact ⟨by omega, by omega, trivial⟩

theorem scoped_compileGates (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hb : 0 < base) (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileGates base ws gs).1 ∧
      ∀ j ∈ (compileGates base ws gs).2, j < base + (compileGates base ws gs).1.length := by
  induction gs generalizing base ws with
  | nil => simpa [compileGates, WellScoped] using hw
  | cons g gs ih =>
    let k := nextWire base ws
    have hlen : base + (compileGate base ws g).length = k+1 := by
      simp [k,nextWire]
      omega
    have hk (i : ℕ) (hi : i ∈ ws ++ [k]) : i < k+1 := by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have h := hw i hi
        simp only [k, nextWire]
        omega
      · omega
    obtain ⟨ht, htws⟩ := ih (k+1) (ws ++ [k]) (by omega) hk
    change WellScoped base ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1) ∧ _
    simp only [compileGates, wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    exact ⟨⟨scoped_compileGate base ws g hb hw, ht⟩, htws⟩

theorem scoped_compileOutputs (base : ℕ) (ws js : List ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileOutputs base ws js).1 ∧
      ∀ j ∈ (compileOutputs base ws js).2, j < base+(compileOutputs base ws js).1.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs, WellScoped]
  | cons j js ih =>
    let k := base+ws.length
    have hlen : base+(select base ws j).length = k+1 := by simp [k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < k+1 := by
      have h := hw i hi
      omega
    obtain ⟨ht, htws⟩ := ih (k+1) (by omega) hk
    change WellScoped base (select base ws j ++ (compileOutputs (k+1) ws js).1) ∧
      ∀ i ∈ k :: (compileOutputs (k+1) ws js).2,
      i < base+(select base ws j ++ (compileOutputs (k+1) ws js).1).length
    simp only [wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    refine ⟨⟨scoped_select base ws j hb hw, ht⟩, ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · omega
    · exact htws i hi

/-- The compiler's gate and output indices are valid for the WW24 straight-line model. -/
theorem compile_wellScoped (ell s : ℕ) (C : RestrictedDec.Circuit) (he : 0 < ell) :
    WellScoped ell (compile ell s C).1 ∧
      ∀ j ∈ (compile ell s C).2, j < ell+(compile ell s C).1.length := by
  unfold compile
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let m := ell + g.1.length
  let outs := compileOutputs m g.2 C.outs
  have hg : WellScoped ell g.1 ∧ ∀ j ∈ g.2, j < m :=
    scoped_compileGates ell _ _ he (by simp)
  have hm : 0 < m := by omega
  obtain ⟨houts, houtws⟩ := scoped_compileOutputs m g.2 C.outs hm hg.2
  change WellScoped ell (g.1 ++ outs.1) ∧ ∀ j ∈ outs.2, j < ell+(g.1 ++ outs.1).length
  simp only [wellScoped_append, List.length_append, ← Nat.add_assoc]
  exact ⟨⟨hg.1,houts⟩,houtws⟩

end PPSLattice.FixedTopology

namespace PPSLattice.GarbRows

theorem padAddress_inj {a b : Str} {g h : ℕ} {r s : Row} {p q : Bool}
    (e : padAddress a g r p = padAddress b h s q) : a = b ∧ g = h ∧ r = s ∧ p = q := by
  have z := congrArg BeyondDS.untup e
  have harg : a = b ∧ encNat g = encNat h ∧ r.1 = s.1 ∧ r.2 = s.2 ∧ p = q := by
    simpa [padAddress] using z
  obtain ⟨rfl, hg, hfst, hsnd, rfl⟩ := harg
  have hg' : g = h := by simpa using congrArg BeyondDS.decNat hg
  exact ⟨rfl,hg', Prod.ext hfst hsnd,rfl⟩

theorem xorLabel_cancel {n : ℕ} (a b : Label n) : xorLabel (xorLabel a b) b = a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xorLabel,ha,hb]

def xorEquiv {n : ℕ} (mask : Label n) : Label n ≃ Label n where
  toFun a := xorLabel a mask
  invFun a := xorLabel a mask
  left_inv a := xorLabel_cancel a mask
  right_inv a := xorLabel_cancel a mask

/-- The gate row addressed by the input labels decrypts exactly to the output label,
regardless of the choice of pad function. -/
theorem decrypt_row {n : ℕ} (label pad₁ pad₂ : Label n) :
    xorLabel (xorLabel (xorLabel (xorLabel label pad₁) pad₂) pad₂) pad₁ = label := by
  rw [xorLabel_cancel, xorLabel_cancel]

@[simp] theorem fill_chosen {n : ℕ} (r : Row) (mask selected : Label n)
    (other : {q : Row // q ≠ r} → Label n) : fill r mask selected other r = xorLabel selected mask := by
  simp [fill]

@[simp] theorem fill_other {n : ℕ} (r : Row) (mask selected : Label n)
    (other : {q : Row // q ≠ r} → Label n) (q : {q : Row // q ≠ r}) :
    fill r mask selected other q = other q := by
  simp [fill,q.property]

def fillEquiv {n : ℕ} (r : Row) (mask : Label n) :
    Label n × ({q : Row // q ≠ r} → Label n) ≃ Table n where
  toFun p := fill r mask p.1 p.2
  invFun t := (xorLabel (t r) mask, fun q => t q)
  left_inv p := by
    apply Prod.ext
    · simp [xorLabel_cancel]
    · funext q
      simp
  right_inv t := by
    funext q
    by_cases h : q = r
    · subst q
      simp [xorLabel_cancel]
    · exact fill_other _ _ _ _ ⟨q,h⟩

/-- Given the nonce and any earlier labels, the simulator's next gate table is exactly
uniform. A fresh output label supplies the randomness in the selected row. -/
theorem uniform_fill {n : ℕ} (r : Row) (mask : Label n) :
    ((PMF.uniformOfFintype (Label n)).bind fun u =>
      (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label n)).map (fill r mask u)) =
      PMF.uniformOfFintype (Table n) := by
  have he := UniformCoins.map_equiv (fillEquiv r mask)
  rw [← UniformCoins.prod, PMF.map_bind] at he
  simp_rw [PMF.map_comp] at he
  exact he

/-- The output decoder mask contributes no information when the requested output
is independently uniform. -/
theorem uniform_decodeMask {m : ℕ} (mask : Label m) :
    (PMF.uniformOfFintype (Label m)).map (fun y => xorLabel y mask) =
      PMF.uniformOfFintype (Label m) :=
  UniformCoins.map_equiv (xorEquiv mask)

/-- Exact multi-gate blindness. The reachable row and mask may depend arbitrarily on
the earlier selected labels, including the fixed key and nonce in the initial state. -/
theorem blindTrace_eq_uniform {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (state : σ) :
    blindTrace last gs state = uniformTrace n m gs.length := by
  induction gs generalizing state with
  | nil =>
    simp only [blindTrace, List.length_nil, uniformTrace]
    rw [show (fun y : Label m => ([],xorLabel y (last state))) =
      (fun z : Label m => (([] : List (Table n)),z)) ∘ (fun y => xorLabel y (last state)) from rfl,
      ← PMF.map_comp, uniform_decodeMask]
  | cons g gs ih =>
    have he := uniform_fill (g.row state) (g.mask state)
    simp only [blindTrace, ih, List.length_cons, uniformTrace]
    rw [← he, PMF.bind_bind]
    congr 1
    funext u
    simp [PMF.map, PMF.bind_bind]

@[simp] theorem wireLabel_seed {n : ℕ} (K : WireKeys n) (b : Bool) :
    seed (wireLabel K b) = K.key b := by
  funext i
  simp [seed, wireLabel]

@[simp] theorem wireLabel_color {n : ℕ} (K : WireKeys n) (b : Bool) :
    color (wireLabel K b) = xor b K.flip := by simp [color, wireLabel]

private theorem cancel_color (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> decide

theorem evalTable_realTable {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (L R O : WireKeys n) (f : Bool → Bool → Bool) (a b : Bool) :
    evalTable F nonce number (realTable F nonce number L R O f) (wireLabel L a) (wireLabel R b)
      = wireLabel O (f a b) := by
  simp [evalTable, realTable, row, xorLabel_cancel]

@[simp] theorem tapeLabels_getD {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (i : ℕ)
    (hi : i < w.length) :
    (tapeLabels K w).getD i (fun _ => false) = wireLabel (K i) (w.getD i false) := by
  simp [tapeLabels, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem tapeLabels_step {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (g : FixedTopology.Gate) :
    tapeLabels K (FixedTopology.step w g) =
      tapeLabels K w ++ [wireLabel (K w.length) (g.table (w.getD g.left false) (w.getD g.right false))] := by
  simp [tapeLabels, FixedTopology.step, List.mapIdx_append]

/-- Perfect label-level correctness through every gate in a well-scoped topology.
The computation works for every choice of keys, masks, and nonce. -/
theorem evalTables_realTables {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (number : ℕ) (K : ℕ → WireKeys n) (w : Str) (gs : List FixedTopology.Gate)
    (h : FixedTopology.WellScoped w.length gs) :
    evalTables F nonce number (FixedTopology.shape gs) (realTables F nonce number w.length K gs)
      (tapeLabels K w) = tapeLabels K (FixedTopology.run w gs) := by
  induction gs generalizing number w with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hl,hr,ht⟩ := h
    simp only [FixedTopology.shape, List.map_cons, realTables, evalTables, tapeLabels_getD K w _ hl,
      tapeLabels_getD K w _ hr, evalTable_realTable, ← tapeLabels_step, FixedTopology.run_cons]
    simpa only [FixedTopology.step_length, FixedTopology.shape] using
      ih (number+1) (FixedTopology.step w g) (by simpa using ht)

/-- The wire's permutation bit decodes its clear Boolean output. -/
theorem evalOutputs_realOutputMasks {n : ℕ} (K : ℕ → WireKeys n) (w : Str)
    (outs : List ℕ) (h : ∀ j ∈ outs, j < w.length) :
    evalOutputs (tapeLabels K w) outs (realOutputMasks K outs) = FixedTopology.read w outs := by
  induction outs with
  | nil => rfl
  | cons j js ih =>
    have hj := h j (by simp)
    have hjs : ∀ a ∈ js, a < w.length := fun a ha => h a (by simp [ha])
    change xor (color ((tapeLabels K w).getD j (fun _ => false))) (K j).flip ::
      evalOutputs (tapeLabels K w) js (realOutputMasks K js) =
      w.getD j false :: FixedTopology.read w js
    rw [tapeLabels_getD K w j hj, wireLabel_color, cancel_color, ih hjs]

/-- The full decoded output of the compiled point-and-permute circuit is exactly the
mission's NAND circuit evaluator. The evaluator uses the public topology only. -/
theorem real_compiled_eval {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hx : x.length = ell) (he : 0 < ell) (hsize : circSize C ≤ s) :
    let c := FixedTopology.compile ell s C
    let t := publicTopology ell s C.outs.length
    evalOutputs (evalTables F nonce 0 t.1 (realTables F nonce 0 ell K c.1)
      (tapeLabels K x)) t.2 (realOutputMasks K c.2) = C.eval x := by
  let c := FixedTopology.compile ell s C
  let t := publicTopology ell s C.outs.length
  have hsame : FixedTopology.sameTopology c = t :=
    FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp)
  obtain ⟨hsc, hout⟩ := FixedTopology.compile_wellScoped ell s C he
  have hgate : t.1 = FixedTopology.shape c.1 := congrArg Prod.fst hsame.symm
  have hidx : t.2 = c.2 := congrArg Prod.snd hsame.symm
  change evalOutputs (evalTables F nonce 0 t.1 (realTables F nonce 0 ell K c.1)
      (tapeLabels K x)) t.2 (realOutputMasks K c.2) = C.eval x
  rw [hgate, hidx, ← hx, evalTables_realTables F nonce 0 K x c.1 (hx.symm ▸ hsc)]
  rw [evalOutputs_realOutputMasks K _ c.2 (fun j hj => by
    simpa [hx] using hout j hj)]
  exact FixedTopology.compile_eval ell s C x hx hsize

private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

theorem uniform_tableWord (n : ℕ) :
    (PMF.uniformOfFintype (Table n)).map tableWord = AvgPHETH.uniformDist (4*n) := by
  unfold tableWord AvgPHETH.uniformDist
  change (PMF.uniformOfFintype (Table n)).map (List.ofFn ∘ tableBits n) = _
  rw [← PMF.map_comp, UniformCoins.map_equiv]

theorem uniformTrace_encode (n m size : ℕ) :
    (uniformTrace n m size).map encodeTrace = AvgPHETH.uniformDist (4*n*size+m) := by
  induction size with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    simp [uniformTrace, encodeTrace, AvgPHETH.uniformDist, PMF.map_comp, Function.comp_def]
  | succ size ih =>
    rw [uniformTrace, PMF.map_bind]
    simp only [PMF.map_comp]
    have he (t : Table n) :
        encodeTrace ∘ (fun b : List (Table n) × Label m => (t :: b.1,b.2)) =
          (fun v : Str => tableWord t ++ v) ∘ encodeTrace := by
      funext b
      simp [encodeTrace, List.append_assoc]
    simp only [he, ← PMF.map_comp, ih]
    rw [show 4*n*(size+1)+m = 4*n+(4*n*size+m) by ring,
      ← uniformDist_bind_append (4*n) (4*n*size+m), ← uniform_tableWord n]
    simp [PMF.map, PMF.bind_bind]

/-- Include the independently uniform nonce in the exact bitstring blindness law.
The arbitrary state may include the nonce and all selected input labels. -/
theorem blindWord_eq_uniform {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (lam : ℕ) (init : Str → σ) :
    ((AvgPHETH.uniformDist lam).bind fun nonce =>
      (blindTrace last gs (init nonce)).map (fun p => nonce ++ encodeTrace p)) =
      AvgPHETH.uniformDist (lam+4*n*gs.length+m) := by
  simp only [blindTrace_eq_uniform]
  have h (nonce : Str) :
      (uniformTrace n m gs.length).map (fun p => nonce ++ encodeTrace p) =
        (AvgPHETH.uniformDist (4*n*gs.length+m)).map (nonce ++ ·) := by
    change (uniformTrace n m gs.length).map ((nonce ++ ·) ∘ encodeTrace) = _
    rw [← PMF.map_comp, uniformTrace_encode]
  simp only [h, uniformDist_bind_append]
  congr 1
  omega

theorem bind_traceFor {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (state : σ) :
    ((PMF.uniformOfFintype (Label m)).bind fun y => traceFor last y gs state) =
      blindTrace last gs state := by
  induction gs generalizing state with
  | nil => rfl
  | cons g gs ih =>
    simp only [traceFor, blindTrace]
    rw [PMF.bind_comm]
    congr 1
    funext u
    rw [PMF.bind_comm]
    congr 1
    funext other
    rw [← ih (g.push state u), PMF.map_bind]

/-- For every fixed set of garbled input labels, mixing the simulator over an
independently uniform target output produces the exact uniform garbled word. -/
theorem bind_simBits {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (taggedInput : List (Label (n+1))) :
    ((PMF.uniformOfFintype (Label outs.length)).bind fun y => simBits F wiring outs taggedInput y) =
      AvgPHETH.uniformDist (n + 4*(n+1)*wiring.length + outs.length) := by
  unfold simBits
  rw [PMF.bind_comm]
  simp_rw [← PMF.map_bind, bind_traceFor]
  simpa using blindWord_eq_uniform (simOutput outs) (wiring.mapIdx (simGate F)) n
    (fun nonce => (nonce,taggedInput))

@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[simp] theorem tableWord_length {n : ℕ} (T : Table n) : (tableWord T).length = 4*n := by
  simp [tableWord]

@[simp] theorem flatMap_tableWord_length {n : ℕ} (T : List (Table n)) :
    (T.flatMap tableWord).length = 4*n*T.length := by
  induction T with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, tableWord_length, ih, List.length_cons, Nat.mul_succ]
    omega

@[simp] theorem readTables_encoded {n : ℕ} (T : List (Table n)) (rest : Str) :
    readTables n T.length (T.flatMap tableWord ++ rest) = T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readTables]
    have hlen : (tableWord t).length = 4*n := tableWord_length t
    have hd : (tableWord t ++ (ts.flatMap tableWord ++ rest)).drop (4*n) =
        ts.flatMap tableWord ++ rest := by rw [← hlen, List.drop_left]
    rw [hd, ih]
    change (tableBits n).symm (readLabel (4*n) (List.ofFn (tableBits n t) ++ _)) :: ts = _
    rw [readLabel_ofFn_append, Equiv.symm_apply_apply]

theorem realTables_size {n : ℕ} (F : PRFFunction n) (nonce : Str) (cnt base : ℕ)
    (K : ℕ → WireKeys n) (gs : List FixedTopology.Gate) :
    (realTables F nonce cnt base K gs).length = gs.length := by
  induction gs generalizing cnt base with
  | nil => rfl
  | cons g gs ih => simp [realTables, ih]

theorem compiledOuts_length (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (FixedTopology.compile ell s C).2.length = C.outs.length := by
  have h (base : ℕ) (ws os : List ℕ) : (FixedTopology.compileOutputs base ws os).2.length = os.length := by
    induction os generalizing base with
    | nil => rfl
    | cons o os ih => simp [FixedTopology.compileOutputs, ih]
  exact h _ _ _

theorem realBits_length {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (hn : nonce.length = n) :
    (realBits F nonce K ell s C).length = FixedTopology.garbledLength n ell s C.outs.length := by
  simp only [realBits, List.length_append, flatMap_tableWord_length, realTables_size,
    realOutputMasks, List.length_map, FixedTopology.compile_gateCount, compiledOuts_length,
    FixedTopology.garbledLength, hn]
  omega

/-- Bitstring-level perfect correctness for the fixed-topology compiled construction. -/
theorem evalBits_realBits {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hn : nonce.length = n) (hx : x.length = ell) (he : 0 < ell) (hsize : circSize C ≤ s) :
    evalBits F ell s (tapeLabels K x) (realBits F nonce K ell s C) = C.eval x := by
  let c := FixedTopology.compile ell s C
  let T := publicTopology ell s C.outs.length
  let tables := realTables F nonce 0 ell K c.1
  let masks := realOutputMasks K c.2
  have hm := realBits_length F nonce K ell s C hn
  have hpayload : realBits F nonce K ell s C = nonce ++ (tables.flatMap tableWord ++ masks) := rfl
  have hsame : FixedTopology.sameTopology c = T :=
    FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp)
  have hT : FixedTopology.shape c.1 = T.1 := congrArg Prod.fst hsame
  have hTlength : T.1.length = tables.length := by
    simpa [FixedTopology.shape, tables, realTables_size] using (congrArg List.length hT).symm
  unfold evalBits
  rw [hm, FixedTopology.decodeOutputWidth_garbledLength]
  change evalOutputs (evalTables F ((realBits F nonce K ell s C).take n) 0 T.1
      (readTables (n+1) T.1.length ((realBits F nonce K ell s C).drop n)) (tapeLabels K x))
    T.2 (((realBits F nonce K ell s C).drop n).drop (4*(n+1)*T.1.length)) = _
  have htake : (realBits F nonce K ell s C).take n = nonce := by
    rw [hpayload]
    exact (congrArg (fun j => (nonce ++ (tables.flatMap tableWord ++ masks)).take j) hn.symm).trans
      List.take_left
  have hdrop : (realBits F nonce K ell s C).drop n = tables.flatMap tableWord ++ masks := by
    rw [hpayload]
    exact (congrArg (fun j => (nonce ++ (tables.flatMap tableWord ++ masks)).drop j) hn.symm).trans
      List.drop_left
  rw [htake, hdrop, hTlength, readTables_encoded, ← flatMap_tableWord_length tables, List.drop_left]
  exact real_compiled_eval F nonce K ell s C x hx he hsize

theorem inputLabels_fullKey (n ell : ℕ) (raw internal x : Str) (hx : x.length = ell) :
    tapeLabels (fullKey n ell raw internal) x = tapeLabels (rawKey n raw) x := by
  apply List.ext_getElem
  · simp [tapeLabels]
  · intro j hj hk
    have h : j < x.length := by simpa [tapeLabels] using hj
    simp [tapeLabels, fullKey, hx ▸ h]

theorem bitsEval_encodeInput (F : PRFFamily) (n ell s : ℕ) (tagged : List (Label (n+1)))
    (ciphertext : Str) :
    bitsEval F ciphertext (encodeInput n ell s tagged) = evalBits (F n) ell s tagged ciphertext := by
  have hm : (readLabel (n+1)) ∘ List.ofFn = (id : Label (n+1) → Label (n+1)) := by
    funext a
    simpa using readLabel_ofFn_append a []
  unfold bitsEval encodeInput
  rw [BeyondDS.untup_tup_checked]
  simp only [List.getD_cons_zero, List.getD_cons_succ, BeyondDS.decNat_encNat_checked]
  simp [bitsEvalUsing, List.map_map, hm]

private theorem uniform_word_length (n : ℕ) (z : Str) (h : z ∈ (AvgPHETH.uniformDist n).support) :
    z.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact List.length_ofFn

theorem circuitLaw_length (F : PRFFamily) (n s ell : ℕ) (raw : Str) (C : RestrictedDec.Circuit)
    (Ct : Str) (h : Ct ∈ (circuitLaw F n s ell raw C).support) :
    Ct.length = FixedTopology.garbledLength n ell s C.outs.length := by
  obtain ⟨nonce, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨internal, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact realBits_length (F n) nonce (fullKey n ell raw internal) ell s C (uniform_word_length n nonce hn)

theorem circuitLaw_correct (F : PRFFamily) (n s ell : ℕ) (raw : Str) (C : RestrictedDec.Circuit)
    (Ct x : Str) (h : Ct ∈ (circuitLaw F n s ell raw C).support)
    (hx : x.length = ell) (he : 0 < ell) (hc : circSize C ≤ s) :
    bitsEval F Ct (inputBits n s ell raw x) = C.eval x := by
  obtain ⟨nonce, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨internal, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rw [inputBits, bitsEval_encodeInput, ← inputLabels_fullKey n ell raw internal x hx]
  exact evalBits_realBits (F n) nonce (fullKey n ell raw internal) ell s C x
    (uniform_word_length n nonce hn) hx he hc

theorem publicTopology_outs (ell s m : ℕ) : (publicTopology ell s m).2.length = m := by
  simpa [publicTopology, FixedTopology.sameTopology] using
    compiledOuts_length ell s (⟨[], List.replicate m 0⟩ : RestrictedDec.Circuit)

theorem publicTopology_size (ell s m : ℕ) :
    (publicTopology ell s m).1.length =
      FixedTopology.baseGateCount ell s + (ell+s+1)*m := by
  simpa [publicTopology, FixedTopology.sameTopology, FixedTopology.shape] using
    FixedTopology.compile_gateCount ell s (⟨[], List.replicate m 0⟩ : RestrictedDec.Circuit)

private theorem simLaw_uniformTyped {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (tagged : List (Label (n+1))) (m : ℕ) (hm : m = outs.length) :
    ((AvgPHETH.uniformDist m).bind fun y => simBits F wiring outs tagged (readLabel outs.length y)) =
      AvgPHETH.uniformDist (n+4*(n+1)*wiring.length+m) := by
  subst m
  change ((PMF.uniformOfFintype (Label outs.length)).map List.ofFn).bind _ = _
  rw [PMF.bind_map]
  have hread (a : Label outs.length) : readLabel outs.length (List.ofFn a) = a := by
    simpa using readLabel_ofFn_append a []
  simpa only [Function.comp_def, hread] using bind_simBits F wiring outs tagged

theorem simulatorLaw_blind (F : PRFFamily) (n s ell m : ℕ) (raw x : Str) :
    ((AvgPHETH.uniformDist m).bind (simulatorLaw F n s ell raw x)) =
      AvgPHETH.uniformDist (FixedTopology.garbledLength n ell s m) := by
  let T := publicTopology ell s m
  let tagged := tapeLabels (rawKey n raw) x
  let law := fun (m : ℕ) (y : Str) =>
    simBits (F n) (publicTopology ell s m).1 (publicTopology ell s m).2 tagged
      (readLabel (publicTopology ell s m).2.length y)
  have h : ∀ (y : Label m), simulatorLaw F n s ell raw x (List.ofFn y) = law m (List.ofFn y) := by
    intro y
    change law (List.ofFn y).length (List.ofFn y) = law m (List.ofFn y)
    rw [List.length_ofFn]
  have replace :
      ((AvgPHETH.uniformDist m).bind (simulatorLaw F n s ell raw x)) =
        ((AvgPHETH.uniformDist m).bind (law m)) := by
    simp only [AvgPHETH.uniformDist, PMF.bind_map, Function.comp_def, h]
  rw [replace]
  have hl : T.2.length = m := publicTopology_outs ell s m
  have he := simLaw_uniformTyped (F n) T.1 T.2 tagged m hl.symm
  have hsize : n+4*(n+1)*T.1.length+m = FixedTopology.garbledLength n ell s m := by
    simp [T, FixedTopology.garbledLength, publicTopology_size]
  rwa [hsize] at he

/-- For the concrete construction, only the uniform runtime and computational game
security remain. All other public garbling obligations are already exact. -/
private theorem publicScheme_isBlind_of_game (F : PRFFamily)
    (security : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |(((publicScheme F).game A lam) true).toReal - 1 / 2|) :
    (publicScheme F).IsBlind := by
  refine ⟨?_, ?_, security, ?_⟩
  · intro lam s ell _ _ _ key _ C _ ct ht
    exact circuitLaw_length F lam s ell key C ct ht
  · intro lam s ell _ _ he key _ C hc x hx ct ht
    exact circuitLaw_correct F lam s ell key C ct x ht hx he hc
  · intro lam s ell _ _ _ key _ C _ x _
    exact simulatorLaw_blind F lam s ell C.outs.length key x

end PPSLattice.GarbRows

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
private noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
private noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
private noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
private noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
private noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

private noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] private theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace BeyondDS

private theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

@[fun_prop] private theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] private theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] private theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] private theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
private def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

private theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] private theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

namespace NativeTupleMachines

private def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] private theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] private theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

private theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

end NativeTupleMachines
end PPSLattice

namespace PPSLattice
namespace UniformCoins

/-- A projection of a uniformly sampled finite product is uniform. -/
private theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
private theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

namespace PPSLattice
namespace UniformCoins

private theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

private theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
private theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
    (f : Str × Str → Str) (hf : Poly f) (p : Polynomial ℕ)
    (hbound : ∀ a, need a ≤ p.eval (code a).length)
    (hprefix : ∀ a r, f (code a, r.take (need a)) = f (code a,r))
    (hlaw : ∀ a, law a = (PMF.uniformOfFintype (Fin (need a) → Bool)).map (fun r => f (code a,List.ofFn r))) :
    PPTSampler code law := by
  refine ⟨fun w => f (NativeTupleMachines.decodePair w), p,
    NativeTupleMachines.raw_of_poly (Poly.comp hf NativeTupleMachines.poly_decodePair), ?_⟩
  intro a
  change law a = (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map
    (fun c => f (NativeTupleMachines.decodePair (BeyondDS.tup [code a,List.ofFn c])))
  simp only [show ∀ w, NativeTupleMachines.decodePair (BeyondDS.tup [code a,w]) = (code a,w) from
    fun w => NativeTupleMachines.decodePair_tup (code a,w)]
  rw [hlaw, ← UniformCoins.map_prefix_of_le (hbound a), PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map)
  funext c
  change f (code a,List.ofFn (fun i : Fin (need a) => c (Fin.castLE (hbound a) i))) = f (code a,List.ofFn c)
  rw [← UniformCoins.ofFn_take_prefix (hbound a), hprefix]

end PPSLattice

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace PPSLattice
@[fun_prop] private theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) :=
  ⟨PolyProgram.natDiv⟩

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

namespace TwoKeyTree
def rawXor (x y : Str) : Str := (x.zip y).map (fun p => xor p.1 p.2)

@[fun_prop] theorem poly_rawXor : Poly (fun x : Str × Str => rawXor x.1 x.2) := by
  unfold rawXor
  refine Poly.list_map (f := fun (_ : Str × Str) (p : Bool × Bool) => xor p.1 p.2) ?_
    Poly.list_zip
  exact Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) ⟨PolyProgram.boolXor⟩ Poly.snd
end TwoKeyTree
end PPSLattice

namespace PPSLattice.GarbRows

private def runtimeRowToFin : Row ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Primitive row position in the packed table. -/
def rowNumber (r : Row) : ℕ := 2*r.1.toNat + r.2.toNat

private theorem rowToFin_val (r : Row) : (runtimeRowToFin r).val = rowNumber r := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def tableIndex {n : ℕ} (r : Row) (k : Fin n) : Fin (4*n) := finProdFinEquiv (runtimeRowToFin r,k)

@[simp] theorem tableIndex_val {n : ℕ} (r : Row) (k : Fin n) :
    (tableIndex r k).val = k.val+n*rowNumber r := by
  simp [tableIndex,finProdFinEquiv,rowToFin_val]

theorem tableBits_symm_index {n : ℕ} (w : Label (4*n)) (r : Row) (k : Fin n) :
    (tableBits n).symm w r k = w (tableIndex r k) := rfl


def rows : List Row := List.ofFn runtimeRowToFin.symm

theorem tableWord_rows {n : ℕ} (T : Table n) :
    tableWord T = rows.flatMap (fun r => List.ofFn (T r)) := by
  unfold tableWord rows
  rw [List.ofFn_mul]
  simp only [List.flatMap_def,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := tableBits_symm_index (tableBits n T) (runtimeRowToFin.symm i) j
  rw [Equiv.symm_apply_apply,tableIndex,Equiv.apply_symm_apply] at h
  convert h.symm using 2
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

end PPSLattice.GarbRows

namespace PPSLattice.FixedTopology

/-- The first expanded wire number at original gate index j. -/
def gateStart (base ell j : ℕ) : ℕ := base+j*(2*ell+j+2)

def gateOutput (base ell j : ℕ) : ℕ := gateStart base ell j+2*(ell+j+1)

theorem gateStart_succ (base ell j : ℕ) :
    gateStart base ell (j+1) = gateOutput base ell j+1 := by
  simp only [gateOutput, gateStart]
  ring

def slots (base : ℕ) (init : List ℕ) (j : ℕ) : List ℕ :=
  init ++ (List.range j).map (gateOutput base init.length)

@[simp] theorem slots_zero (base : ℕ) (init : List ℕ) : slots base init 0 = init := by
  simp [slots]

@[simp] theorem slots_length (base : ℕ) (init : List ℕ) (j : ℕ) :
    (slots base init j).length = init.length+j := by simp [slots]

theorem slots_succ (base : ℕ) (init : List ℕ) (j : ℕ) :
    slots base init (j+1) = slots base init j ++ [gateOutput base init.length j] := by
  simp [slots, List.range_succ, List.append_assoc]

theorem compileGates_closedForm (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    compileGates (gateStart base init.length j) (slots base init j) raw =
      ((raw.mapIdx (fun k g =>
          compileGate (gateStart base init.length (j+k)) (slots base init (j+k)) g)).flatten,
        slots base init (j+raw.length)) := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, ih, List.mapIdx_cons,
      List.flatten_cons, List.length_cons, Nat.add_zero]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have he (k : ℕ) : j+1+k = j+(k+1) := by omega
    simp only [he]

/-- The generated topology's size is available without constructing the gate list. -/
theorem length_compileGates_exact (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    (compileGates (gateStart base init.length j) (slots base init j) raw).1.length =
      gateStart base init.length (j+raw.length) - gateStart base init.length j := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, List.length_append,
      length_compileGate, slots_length, ih, List.length_cons]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have h := gateStart_succ base init.length j
    simp only [gateOutput] at h
    have hmono : gateStart base init.length (j+1) ≤ gateStart base init.length (j+1+gs.length) := by
      simp only [gateStart]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    omega

theorem compileOutputs_closedForm (base : ℕ) (ws js : List ℕ) (j : ℕ) :
    compileOutputs (base+j*(ws.length+1)) ws js =
      ((js.mapIdx (fun i out => select (base+(j+i)*(ws.length+1)) ws out)).flatten,
        (List.range js.length).map (fun i => base+(j+i)*(ws.length+1)+ws.length)) := by
  induction js generalizing j with
  | nil => rfl
  | cons o os ih =>
    have h : base+j*(ws.length+1)+ws.length+1 = base+(j+1)*(ws.length+1) := by ring
    simp only [compileOutputs, h, ih, List.mapIdx_cons, List.flatten_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have haa (i : ℕ) :
        base+(j+(i+1))*(ws.length+1)+ws.length = base+(j+1+i)*(ws.length+1)+ws.length := by
      rw [show j+(i+1)=j+1+i by omega]
    have he (i : ℕ) : j+(i+1)=j+1+i := by omega
    have hfun :
        (fun i out => select (base+(j+(i+1))*(ws.length+1)) ws out) =
        (fun i out => select (base+(j+1+i)*(ws.length+1)) ws out) := by
      funext i out
      rw [he i]
    have hpos :
        (fun i => base+(j+i)*(ws.length+1)+ws.length) ∘ Nat.succ =
        (fun i => base+(j+1+i)*(ws.length+1)+ws.length) := by
      funext i
      exact haa i
    rw [hfun,hpos]

theorem baseGateCount_closedForm (ell s : ℕ) :
    baseGateCount ell s = s*(2*ell+s+2) := by
  have h := length_compileGates_exact ell (List.range ell) 0 (padded s [])
  rw [show (padded s ([] : List (ℕ × ℕ))).length = s by simp [padded]] at h
  simp only [List.length_range, slots_zero, gateStart, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, Nat.add_sub_cancel_left] at h
  simpa [baseGateCount, compile, compileOutputs] using h

end PPSLattice.FixedTopology

namespace PPSLattice.GarbRows

private def setupCode (x : ℕ × ℕ × ℕ) : Str :=
  BeyondDS.tup [encNat x.1, encNat x.2.1, encNat x.2.2]

private def initCoins (w : Str × Str) : Str :=
  let fs := BeyondDS.untup w.1
  let n := BeyondDS.decNat (fs.getD 0 [])
  let ell := BeyondDS.decNat (fs.getD 2 [])
  w.2.take ((2*n+1)*ell)

private theorem initCoins_eval (a : ℕ × ℕ × ℕ) (r : Str) :
    initCoins (setupCode a,r) = r.take ((2*a.1+1)*a.2.2) := by simp [initCoins, setupCode]

private theorem poly_initCoins : Poly initCoins := by
  unfold initCoins
  dsimp only
  have h : Poly (fun w : Str × Str =>
      (2*BeyondDS.decNat ((BeyondDS.untup w.1).getD 0 [])+1) *
        BeyondDS.decNat ((BeyondDS.untup w.1).getD 2 [])) := by fun_prop
  exact Poly.comp poly_take (Poly.pair Poly.snd h)

/-- The setup algorithm samples exactly two seeds and one color bit per input wire. -/
theorem publicScheme_setup_runtime (F : PRFFamily) :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1, encNat a.2.1, encNat a.2.2])
      (fun a => (publicScheme F).setup a.1 a.2.1 a.2.2) := by
  change PPTSampler setupCode _
  refine PPTSampler.of_native_prefix setupCode (fun a => (2*a.1+1)*a.2.2) _ initCoins poly_initCoins
    ((2*Polynomial.X+1)*Polynomial.X) ?_ ?_ ?_
  · intro a
    let L := (setupCode a).length
    have hl : L = 2*(a.1+a.2.1+a.2.2+6) := by
      simp [L, setupCode, BeyondDS.tup_length_eq, encNat]
      omega
    have hn : 2*a.1+1 ≤ 2*L+1 := by omega
    have he : a.2.2 ≤ L := by omega
    simpa [L] using Nat.mul_le_mul hn he
  · intro a r
    simp [initCoins_eval, List.take_take]
  · intro a
    unfold publicScheme AvgPHETH.uniformDist
    simp only [initCoins_eval]
    congr 1
    funext c
    symm
    apply List.take_of_length_le
    simp

@[fun_prop] private theorem poly_xor : Poly (fun p : Bool × Bool => xor p.1 p.2) := by
  have hb : Poly (fun p : Bool × Bool => (p.1 || p.2) && !(p.1 && p.2)) := by fun_prop
  convert hb using 1
  funext p
  cases p.1 <;> cases p.2 <;> decide

/-- Compute the selected seed from the register and attach its permuted color. The
unary parameter field provides the clock for generating the seed bits. -/
def nativeWire (nField raw : Str) (j : ℕ) (b : Bool) : Str :=
  let n := BeyondDS.decNat nField
  let base := (2*n+1)*j
  let start := base+(if b then n else 0)
  (boundedRange nField n).map (fun i => raw.getD (start+i) false) ++
    [xor b (raw.getD (base+2*n) false)]

@[fun_prop] theorem poly_nativeWire : Poly (fun p : Str × Str × ℕ × Bool =>
    nativeWire p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeWire
  dsimp only
  let start (p : Str × Str × ℕ × Bool) :=
    (2*BeyondDS.decNat p.1+1)*p.2.2.1+(if p.2.2.2 then BeyondDS.decNat p.1 else 0)
  have hword : Poly (fun p : Str × Str × ℕ × Bool =>
      ((boundedRange p.1 (BeyondDS.decNat p.1)).map fun i => p.2.1.getD (start p+i) false)) := by
    apply Poly.list_map
    · unfold start
      fun_prop
    · fun_prop
  refine Poly.comp Poly.list_append (Poly.pair hword ?_)
  fun_prop

theorem nativeWire_exact (nField raw : Str) (j : ℕ) (b : Bool) :
    nativeWire nField raw j b =
      List.ofFn (wireLabel (rawKey (BeyondDS.decNat nField) raw j) b) := by
  let n := BeyondDS.decNat nField
  let K := rawKey n raw j
  have h : List.ofFn (wireLabel K b) = List.ofFn (K.key b) ++ [xor b K.flip] := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn
      funext i
      rw [show (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc from Fin.ext rfl]
      apply Fin.lastCases_castSucc
    · apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hzero : i = 0 := by
          simp at hi'
          omega
        subst i
        have hfin : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
        simp [wireLabel,hfin]
  rw [nativeWire, boundedRange_of_le _ _ (BeyondDS.decNat_le_length nField), h]
  congr 1
  apply List.ext_getElem
  · simp [n]
  · intro k hk hk'
    simp [K, rawKey, n]

private def inputMachine (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let lam := fs.getD 0 []
  let s := fs.getD 1 []
  let ell := fs.getD 2 []
  let raw := fs.getD 3 []
  let x := fs.getD 4 []
  let ws := (List.range x.length).map (fun j => nativeWire lam raw j (x.getD j false))
  BeyondDS.tup [lam,ell,s,BeyondDS.tup ws]

private theorem poly_inputMachine : Poly inputMachine := by
  unfold inputMachine
  dsimp only
  let field (w : Str) (i : ℕ) := (BeyondDS.untup w).getD i []
  have hp : Poly (fun w : Str => (List.range (field w 4).length).map
      (fun j => nativeWire (field w 0) (field w 3) j ((field w 4).getD j false))) := by
    apply Poly.list_map
    · unfold field
      fun_prop
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) (g := fun w : Str => field w 4)
        Poly.list_indices (by unfold field; fun_prop)
  have htup := Poly.comp poly_tup hp
  have hfield (j : ℕ) : Poly (fun w : Str => field w j) := by unfold field; fun_prop
  exact Poly.comp poly_tup (Poly.comp Poly.list_cons (Poly.pair (hfield 0)
    (Poly.comp Poly.list_cons (Poly.pair (hfield 2)
    (Poly.comp Poly.list_cons (Poly.pair (hfield 1)
    (Poly.comp Poly.list_cons (Poly.pair htup (OAI.MetricKMedian.Binary.Automatic.Poly.const [])))))))))

/-- InpGarb computes the exact tagged-input word for every typed input, including
malformed raw key lengths under the default-false mission convention. -/
theorem publicScheme_inpGarb_runtime (F : PRFFamily) :
    PolyTimeOn (fun a : PublicGarb.Context × Str => PublicGarb.argsCode a.1 [a.2])
      (fun a => (publicScheme F).inpGarb a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  refine ⟨inputMachine, NativeTupleMachines.raw_of_poly poly_inputMachine, ?_⟩
  intro a
  rcases a with ⟨⟨lam,s,ell,raw⟩, x⟩
  change inputMachine (BeyondDS.tup [encNat lam,encNat s,encNat ell,raw,x]) = inputBits lam s ell raw x
  simp only [inputMachine, BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ,
    inputBits, encodeInput, tapeLabels]
  apply congrArg (fun v : Str => BeyondDS.tup [encNat lam,encNat ell,encNat s,v])
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hh : j < x.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some]
    exact (nativeWire_exact (encNat lam) raw j x[j]).trans
      (congrArg (fun n => List.ofFn (wireLabel (rawKey n raw j) x[j])) (BeyondDS.decNat_encNat_checked lam))

end PPSLattice.GarbRows

namespace PPSLattice.FixedTopology

/-- The compiler needs only four truth tables, so the native implementation stores a code. -/
abbrev GateCode := ℕ × ℕ × ℕ

def interpret (g : GateCode) : Gate :=
  ⟨g.1,g.2.1,fun a b =>
    if g.2.2 = 1 then a else if g.2.2 = 2 then b else if g.2.2 = 3 then !(a && b) else false⟩

@[fun_prop] theorem poly_mapIdx_native {α β γ : Type} [Coding α]
    [Coding β] [Coding γ]
    [Inhabited β] [Inhabited γ] (f : α → ℕ → β → γ) (xs : α → List β)
    (hf : Poly (fun y : α × (β × ℕ) => f y.1 y.2.2 y.2.1)) (hx : Poly xs) :
    Poly (fun x => (xs x).mapIdx (f x)) := by
  simp only [List.mapIdx_eq_zipIdx_map, List.zipIdx_eq_zip_range', ← List.range_eq_range']
  exact Poly.list_map (f := fun x (w : β × ℕ) => f x w.2 w.1) hf
    (Poly.comp Poly.list_zip (Poly.pair hx (Poly.comp (f := fun bs : List β => List.range bs.length) Poly.list_indices hx)))

private theorem selectSteps_index (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    selectSteps base ws i =
      ws.mapIdx (fun j wire => ⟨wire,base+j,fun a b => if i = some j then a else b⟩) := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih =>
    have h (k : ℕ) : advance i = some k ↔ i = some (k+1) := by
      cases i with
      | none => simp [advance]
      | some j => cases j <;> simp [advance]
    simp only [selectSteps, List.mapIdx_cons, Nat.add_zero, ih]
    rw [show (fun j wire => (⟨wire,base+1+j,fun a b => if advance i = some j then a else b⟩ : Gate)) =
      (fun j wire => ⟨wire,base+(j+1),fun a b => if i = some (j+1) then a else b⟩) by
        funext j wire
        simp [h,Nat.add_right_comm, Nat.add_assoc]]

def nativeSelect (base : ℕ) (ws : List ℕ) (out : ℕ) : List GateCode :=
  (0,0,0) :: ws.mapIdx (fun j w => (w,base+j,if out = j then 1 else 2))

@[fun_prop] theorem poly_nativeSelect : Poly (fun a : ℕ × List ℕ × ℕ =>
    nativeSelect a.1 a.2.1 a.2.2) := by
  unfold nativeSelect
  have h : Poly (fun a : ℕ × List ℕ × ℕ =>
    a.2.1.mapIdx (fun j w => (w,a.1+j,if a.2.2 = j then 1 else 2))) := by
    apply poly_mapIdx_native <;> fun_prop
  exact Poly.comp (f := fun a : GateCode × List GateCode => a.1::a.2)
    Poly.list_cons (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const (0,0,0)) h)

theorem nativeSelect_exact (base : ℕ) (ws : List ℕ) (out : ℕ) :
    (nativeSelect base ws out).map interpret = select base ws out := by
  rw [nativeSelect, List.map_cons, select, selectSteps_index]
  congr 1
  have h (j w : ℕ) :
      interpret (w,base+j,if out = j then 1 else 2) =
        (⟨w,base+j,fun a b => if some out = some j then a else b⟩ : Gate) := by
    by_cases he : out = j <;> simp [interpret, he]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact h _ _

def nativeBlock (base : ℕ) (ws : List ℕ) (g : ℕ × ℕ) (real : Bool) :
    List GateCode :=
  nativeSelect base ws g.1 ++ nativeSelect (base+ws.length+1) ws g.2 ++
    [(base+ws.length,base+ws.length+1+ws.length,if real then 3 else 0)]

@[fun_prop] theorem poly_nativeBlock : Poly (fun a : ℕ × List ℕ × (ℕ × ℕ) × Bool =>
    nativeBlock a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold nativeBlock
  fun_prop

theorem nativeBlock_exact (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (nativeBlock base ws (g.getD (0,0)) g.isSome).map interpret = compileGate base ws g := by
  cases g <;> simp [nativeBlock, compileGate, nativeSelect_exact, interpret]

def nativeSlots (clock : Str) (ell j : ℕ) : List ℕ :=
  boundedRange clock ell ++ (boundedRange clock j).map (gateOutput ell ell)

@[fun_prop] theorem poly_gateStart : Poly (fun a : ℕ × ℕ × ℕ => gateStart a.1 a.2.1 a.2.2) := by
  unfold gateStart
  fun_prop

@[fun_prop] theorem poly_gateOutput : Poly (fun a : ℕ × ℕ × ℕ => gateOutput a.1 a.2.1 a.2.2) := by
  unfold gateOutput
  fun_prop

@[fun_prop] theorem poly_nativeSlots : Poly (fun a : Str × ℕ × ℕ =>
    nativeSlots a.1 a.2.1 a.2.2) := by
  unfold nativeSlots
  have h : Poly (fun a : Str × ℕ × ℕ =>
    (boundedRange a.1 a.2.2).map (gateOutput a.2.1 a.2.1)) := by
    exact Poly.list_map (f := fun (a : Str × ℕ × ℕ) j => gateOutput a.2.1 a.2.1 j)
      (as := fun a => boundedRange a.1 a.2.2) (by fun_prop) (by fun_prop)
  exact Poly.comp Poly.list_append (Poly.pair
    (Poly.comp poly_boundedRange (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))) h)

theorem nativeSlots_exact (clock : Str) (ell j : ℕ) (he : ell ≤ clock.length) (hj : j ≤ clock.length) :
    nativeSlots clock ell j = slots ell (List.range ell) j := by
  simp [nativeSlots, slots, boundedRange_of_le _ _ he, boundedRange_of_le _ _ hj]

/-- Compile the gates and outputs by closed arithmetic wire indexing and nested maps.
The clock needs to cover only the gate budget and original input width. -/
def nativePlan (clock : Str) (ell s : ℕ) (gs : List (ℕ × ℕ)) (outs : List ℕ) :
    List GateCode × List ℕ :=
  let a := (boundedRange clock s).flatMap fun j =>
    nativeBlock (gateStart ell ell j) (nativeSlots clock ell j)
      (gs.getD j (0,0)) (decide (j < gs.length))
  let base := gateStart ell ell s
  let ws := nativeSlots clock ell s
  let b := (outs.mapIdx (fun j w => nativeSelect (base+j*(ws.length+1)) ws w)).flatten
  let co := (List.range outs.length).map (fun j => base+j*(ws.length+1)+ws.length)
  (a++b,co)

@[fun_prop] theorem poly_flatten_natGates : Poly (List.flatten : List (List GateCode) → List GateCode) := by
  simpa [List.flatMap_def] using
    (Poly.list_flatMap (f := fun (_ : List (List GateCode)) (z : List GateCode) => z)
      (as := id) Poly.snd Poly.identity)

abbrev PlanInput := Str × ℕ × ℕ × List (ℕ × ℕ) × List ℕ

theorem poly_nativePlan : Poly (fun a : PlanInput =>
    nativePlan a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  unfold nativePlan
  dsimp only
  let start (a : PlanInput) := gateStart a.2.1 a.2.1 a.2.2.1
  let ws (a : PlanInput) := nativeSlots a.1 a.2.1 a.2.2.1
  let emit (a : PlanInput) (j w : ℕ) := nativeSelect (start a+j*((ws a).length+1)) (ws a) w
  have hb : Poly (fun a : PlanInput => a.2.2.2.2.mapIdx (emit a)) := by
    apply poly_mapIdx_native
    · unfold emit
      unfold start ws
      fun_prop
    · fun_prop
  have ha : Poly (fun a : PlanInput => (boundedRange a.1 a.2.2.1).flatMap fun j =>
      nativeBlock (gateStart a.2.1 a.2.1 j) (nativeSlots a.1 a.2.1 j) (a.2.2.2.1.getD j (0,0))
        (decide (j < a.2.2.2.1.length))) := by
    apply Poly.list_flatMap <;> fun_prop
  have hc : Poly (fun a : PlanInput => (List.range a.2.2.2.2.length).map
      (fun j => start a+j*((ws a).length+1)+(ws a).length)) := by
    apply Poly.list_map
    · unfold start ws
      fun_prop
    · exact Poly.comp (f := fun xs : List ℕ => List.range xs.length) (g := fun a : PlanInput => a.2.2.2.2)
        Poly.list_indices (by fun_prop)
  exact Poly.pair (Poly.comp Poly.list_append (Poly.pair ha (Poly.comp poly_flatten_natGates hb))) hc

private theorem mapIdx_getD {α β : Type} (f : ℕ → α → β) (xs : List α) (d : α) :
    xs.mapIdx f = (List.range xs.length).map (fun i => f i (xs.getD i d)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < xs.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem padded_length' (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

private theorem padded_getD (s : ℕ) (gs : List (ℕ × ℕ)) (j : ℕ) (hj : j < s) :
    (padded s gs).getD j none = if j < gs.length then some (gs.getD j (0,0)) else none := by
  unfold padded
  by_cases h : j < gs.length
  · have hh : j < ((gs.take s).map some).length := by simp [hj,h]
    rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left hh]
    simp only [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ h]
  · have hh : ((gs.take s).map some).length ≤ j := by
      simp only [List.length_map,List.length_take]
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hh,
      List.getElem?_replicate, h, if_false]
    split <;> rfl

private theorem gateStart_zero (base ell : ℕ) : gateStart base ell 0 = base := by
  simp [gateStart]

private theorem map_mapIdx_eq {α β γ : Type} (g : β → γ) (f : ℕ → α → β) (xs : List α) :
    (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The bounded native planner has exactly the same gate tables and output wire indices
as the fixed-topology compiler on the encoded public size parameters. -/
theorem nativePlan_exact (clock : Str) (ell s : ℕ) (C : RestrictedDec.Circuit)
    (he : ell ≤ clock.length) (hs : s ≤ clock.length) :
    let p := nativePlan clock ell s C.gates C.outs
    (p.1.map interpret,p.2) = compile ell s C := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let ws := slots ell (List.range ell) s
  let base := gateStart ell ell s
  have hlen := padded_length' s C.gates
  have hg := compileGates_closedForm ell (List.range ell) 0 (padded s C.gates)
  simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at hg
  have hg1 := congrArg Prod.fst hg
  have hg2 : g.2 = ws := congrArg Prod.snd hg
  have hbase : ell+g.1.length = base := by
    have h := length_compileGates_exact ell (List.range ell) 0 (padded s C.gates)
    simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at h
    change g.1.length = base-ell at h
    have hb : ell ≤ base := by simp [base,gateStart]
    omega
  have hm : ((boundedRange clock s).flatMap fun j =>
      nativeBlock (gateStart ell ell j) (nativeSlots clock ell j)
        (C.gates.getD j (0,0)) (decide (j < C.gates.length))).map interpret = g.1 := by
    rw [boundedRange_of_le _ _ hs, List.map_flatMap]
    have heq : g.1 = (List.range s).flatMap (fun j =>
      compileGate (gateStart ell ell j) (slots ell (List.range ell) j)
        ((padded s C.gates).getD j none)) := by
      rw [mapIdx_getD _ _ none, hlen] at hg1
      exact hg1
    rw [heq]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hi := List.mem_range.mp hj
    rw [nativeSlots_exact _ _ _ he (by omega), padded_getD _ _ _ hi]
    by_cases h : j < C.gates.length
    · simpa [h] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j)
        (some (C.gates.getD j (0,0)))
    · have hdef : C.gates.getD j (0,0) = (0,0) := by simp [Nat.le_of_not_lt h]
      simpa [h,hdef] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j) none
  have hout := compileOutputs_closedForm base ws C.outs 0
  simp only [Nat.zero_mul, Nat.add_zero,Nat.zero_add] at hout
  simp only [nativePlan, compile, List.map_append, hm, nativeSlots_exact _ _ _ he hs]
  change (g.1 ++ ((C.outs.mapIdx (fun j w => nativeSelect (base+j*(ws.length+1)) ws w)).flatten).map interpret,
      (List.range C.outs.length).map (fun j => base+j*(ws.length+1)+ws.length)) =
    (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1,
      (compileOutputs (ell+g.1.length) g.2 C.outs).2)
  rw [hbase,hg2,hout]
  congr 1
  rw [List.map_flatten, map_mapIdx_eq]
  simp only [nativeSelect_exact]

end PPSLattice.FixedTopology

namespace PPSLattice.GarbRows

/-- Feed uniformly generated gate tables into the deterministic evaluator state update. -/
def consumeTables {σ : Type} {n : ℕ} :
    List (SimGate σ n) → List (Table n) → σ → σ
  | g :: gs, t :: ts, st =>
    consumeTables gs ts (g.push st (xorLabel (t (g.row st)) (g.mask st)))
  | _, _, st => st

noncomputable def uniformTables (n : ℕ) : ℕ → PMF (List (Table n))
  | 0 => PMF.pure []
  | k+1 => (PMF.uniformOfFintype (Table n)).bind fun t => (uniformTables n k).map (t :: ·)

/-- Equivalently simulate by sampling all gate tables uniformly and recovering their
implied output labels by the public evaluation rule. -/
theorem traceFor_fromUniform {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m)
    (gs : List (SimGate σ n)) (st : σ) :
    traceFor last y gs st = (uniformTables n gs.length).map
      (fun ts => (ts,xorLabel y (last (consumeTables gs ts st)))) := by
  induction gs generalizing st with
  | nil => simp [traceFor, uniformTables, consumeTables, PMF.pure_map]
  | cons g gs ih =>
    let continuation := fun t : Table n =>
      (uniformTables n gs.length).map (fun ts =>
        (t :: ts, xorLabel y (last (consumeTables gs ts
          (g.push st (xorLabel (t (g.row st)) (g.mask st)))))))
    have hr : ((PMF.uniformOfFintype (Table n)).bind continuation) =
        (uniformTables n (g::gs).length).map
          (fun ts => (ts,xorLabel y (last (consumeTables (g::gs) ts st)))) := by
      simp [uniformTables, PMF.map_bind, PMF.map_comp, continuation, consumeTables, Function.comp_def]
    rw [← hr, ← uniform_fill (g.row st) (g.mask st), PMF.bind_bind]
    simp only [traceFor, ih, PMF.bind_map, PMF.map_comp]
    congr 1
    funext u
    congr 1
    funext other
    simp [continuation, Function.comp_def, xorLabel_cancel]

/-- The joint circuit simulator has an equivalent deterministic transformation of
one uniform string containing all gate rows. -/
theorem uniformTables_word (n k : ℕ) :
    (uniformTables n k).map (fun ts => ts.flatMap tableWord) = AvgPHETH.uniformDist (4*n*k) := by
  induction k with
  | zero =>
    have hz : AvgPHETH.uniformDist 0 = PMF.pure [] := by
      unfold AvgPHETH.uniformDist
      change (PMF.uniformOfFintype (Fin 0 → Bool)).map (Function.const _ []) = _
      exact PMF.map_const _ _
    rw [Nat.mul_zero,hz]
    simp [uniformTables, PMF.pure_map]
  | succ k ih =>
    rw [uniformTables, PMF.map_bind]
    simp only [PMF.map_comp]
    have he (t : Table n) :
        (fun ts : List (Table n) => ts.flatMap tableWord) ∘ (t :: ·) =
          (tableWord t ++ ·) ∘ (fun ts : List (Table n) => ts.flatMap tableWord) := by
      funext ts
      simp
    simp only [he, ← PMF.map_comp, ih, Nat.mul_succ]
    rw [show 4*n*k+4*n = 4*n+4*n*k by omega, ← uniformDist_bind_append (4*n) (4*n*k),
      ← uniform_tableWord n]
    simp [PMF.bind_map, Function.comp_def]

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-- The joint nonce and wire keys can be represented by one fixed-length fair tape. -/
theorem circuitLaw_fromUniformWord (F : PRFFamily) (n s ell : ℕ) (raw : Str)
    (C : RestrictedDec.Circuit) :
    let count := (2*n+1)*(FixedTopology.compile ell s C).1.length
    circuitLaw F n s ell raw C = (AvgPHETH.uniformDist (n+count)).map (fun w =>
      realBits (F n) (w.take n) (fullKey n ell raw ((w.drop n).take count)) ell s C) := by
  let count := (2*n+1)*(FixedTopology.compile ell s C).1.length
  change (AvgPHETH.uniformDist n).bind (fun nonce => (AvgPHETH.uniformDist count).map
      (fun keys => realBits (F n) nonce (fullKey n ell raw keys) ell s C)) = _
  have hh := uniformDist_bind_append n count
  rw [← hh,PMF.map_bind]
  refine bind_congr_support _ _ _ ?_
  intro nonce hn
  rw [PMF.map_comp]
  change (AvgPHETH.uniformDist count).bind _ = (AvgPHETH.uniformDist count).bind _
  apply bind_congr_support
  intro keys hk
  have hnon := uniform_length n nonce hn
  have hkey := uniform_length count keys hk
  simp only [Function.comp_apply]
  have ht : (nonce++keys).take n = nonce := hnon ▸ List.take_left
  have hd : (nonce++keys).drop n = keys := hnon ▸ List.drop_left
  rw [ht,hd,List.take_of_length_le hkey.le]

end PPSLattice.GarbRows


namespace PPSLattice.GarbRows

theorem consumeTables_evalTables {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (wiring : List (ℕ × ℕ)) (ts : List (Table (n+1))) (inputs : List (Label (n+1))) :
    consumeTables (wiring.mapIdx (fun i w => simGate F (number+i) w)) ts (nonce,inputs) =
      (nonce, evalTables F nonce number wiring ts inputs) := by
  induction wiring generalizing ts inputs number with
  | nil => rfl
  | cons g wiring ih =>
    cases ts with
    | nil => cases g; simp [List.mapIdx_cons, consumeTables, evalTables]
    | cons t ts =>
      rcases g with ⟨l,r⟩
      simp only [List.mapIdx_cons,Nat.add_zero,consumeTables,evalTables]
      have hf :
          (fun i w => simGate F (number+(i+1)) w) =
          (fun i w => simGate F (number+1+i) w) := by
        funext i w
        rw [show number+(i+1) = number+1+i by omega]
      rw [hf]
      simpa only [simGate,evalTable] using
        ih (number+1) ts (inputs ++ [evalTable F nonce number t
          (inputs.getD l (fun _ => false)) (inputs.getD r (fun _ => false))])

theorem uniformTables_support_length (n k : ℕ) (ts : List (Table n))
    (h : ts ∈ (uniformTables n k).support) : ts.length = k := by
  induction k generalizing ts with
  | zero =>
    simpa [uniformTables, PMF.support_pure] using h
  | succ k ih =>
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨rest,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    simp [ih _ hr]

theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply bind_congr_support
  intro a ha
  simp [h a ha]

/-- Same simulator law, with uniformly random nonce and table bytes generated first. -/
theorem simBits_fromWord {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (tagged : List (Label (n+1))) (y : Label outs.length) :
    let width := 4*(n+1)*wiring.length
    simBits F wiring outs tagged y = (AvgPHETH.uniformDist (n+width)).map (fun coins =>
      let nonce := coins.take n
      let raw := (coins.drop n).take width
      let ts := readTables (n+1) wiring.length raw
      let tape := evalTables F nonce 0 wiring ts tagged
      nonce ++ raw ++ List.ofFn (xorLabel y (simOutput outs (nonce,tape)))) := by
  let width := 4*(n+1)*wiring.length
  unfold simBits
  dsimp only
  rw [← uniformDist_bind_append n width,PMF.map_bind]
  refine bind_congr_support _ _ _ ?_
  intro nonce hn
  rw [traceFor_fromUniform,PMF.map_comp,PMF.map_comp]
  have hx : (AvgPHETH.uniformDist width).map
    (fun raw => nonce ++ raw ++ List.ofFn (xorLabel y (simOutput outs
      (nonce, evalTables F nonce 0 wiring (readTables (n+1) wiring.length raw) tagged)))) =
    (AvgPHETH.uniformDist width).map
      ((fun coins =>
        let c := coins.take n
        let b := (coins.drop n).take width
        c ++ b ++ List.ofFn (xorLabel y (simOutput outs
          (c,evalTables F c 0 wiring (readTables (n+1) wiring.length b) tagged)))) ∘ (nonce ++ ·)) := by
    apply map_congr_support
    intro raw hr
    have hnonce := uniform_length n nonce hn
    have hraw := uniform_length width raw hr
    have ht : (nonce++raw).take n = nonce := hnonce ▸ List.take_left
    have hd : (nonce++raw).drop n = raw := hnonce ▸ List.drop_left
    simp only [Function.comp_apply,ht,hd,List.take_of_length_le hraw.le]
  rw [← hx, show AvgPHETH.uniformDist width =
    (uniformTables (n+1) wiring.length).map (fun ts => ts.flatMap tableWord) from (uniformTables_word _ _).symm,
    PMF.map_comp]
  simp only [List.length_mapIdx]
  apply map_congr_support
  intro ts hts
  have hsize := uniformTables_support_length _ _ _ hts
  have hdecode : readTables (n+1) wiring.length (ts.flatMap tableWord) = ts := by
    rw [← hsize]
    simpa using readTables_encoded ts []
  simp only [Function.comp_apply, encodeTrace,hdecode, ← List.append_assoc]
  congr 1
  have hu := consumeTables_evalTables F nonce 0 wiring ts tagged
  simp only [Nat.zero_add] at hu
  rw [hu]

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

/-- An exact-width total bit-word slice, using a public clock and default-false reads. -/
def sliceWidth (clock data : Str) (off count : ℕ) : Str :=
  (boundedRange clock count).map fun i => data.getD (off+i) false

@[fun_prop] theorem poly_sliceWidth : Poly (fun p : Str × Str × ℕ × ℕ =>
    sliceWidth p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold sliceWidth
  exact Poly.list_map (f := fun (p : Str × Str × ℕ × ℕ) i => p.2.1.getD (p.2.2.1+i) false)
    (as := fun p => boundedRange p.1 p.2.2.2) (by fun_prop) (by fun_prop)

theorem sliceWidth_exact (clock data : Str) (off count : ℕ) (h : count ≤ clock.length) :
    sliceWidth clock data off count =
      List.ofFn (fun i : Fin count => data.getD (off+i.val) false) := by
  rw [sliceWidth, boundedRange_of_le _ _ h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem sliceWidth_le (clock data : Str) (off count : ℕ) :
    (sliceWidth clock data off count).length ≤ count := by
  simp [sliceWidth, boundedRange]

/-- One uniform polynomial-time machine can evaluate the PRF family at unary width,
on a padded key and an arbitrary address word. -/
def prfWord (F : PRFFamily) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let n := BeyondDS.decNat (fs.getD 0 [])
  let k := readLabel n (fs.getD 1 [])
  let q := fs.getD 2 []
  List.ofFn (F n k q)

theorem prfWord_args (F : PRFFamily) (nField k q : Str) :
    prfWord F (BeyondDS.tup [nField,k,q]) =
      List.ofFn (F (BeyondDS.decNat nField) (readLabel (BeyondDS.decNat nField) k) q) := by
  unfold prfWord
  rw [BeyondDS.untup_tup_checked]
  rfl

@[fun_prop] theorem poly_rowNumber : Poly rowNumber := by
  have h : Poly (Bool.toNat) :=
    ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat (by intro a b hab; simpa [encodeBool] using hab)⟩
  unfold rowNumber
  have h₁ : Poly (fun p : Row => p.1.toNat) := Poly.comp h Poly.fst
  have h₂ : Poly (fun p : Row => p.2.toNat) := Poly.comp h Poly.snd
  fun_prop

def nativeAddress (nonce gate : Str) (r : Row) (port : Bool) : Str :=
  BeyondDS.tup [nonce, gate, [r.1,r.2,port]]

@[fun_prop] theorem poly_nativeAddress : Poly (fun p : Str × Str × Row × Bool =>
    nativeAddress p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold nativeAddress; fun_prop

def nativePad (machine : Str → Str) (nField nonce gate : Str) (r : Row) (a b : Str) : Str :=
  TwoKeyTree.rawXor (machine (BeyondDS.tup [nField,a,nativeAddress nonce gate r false]))
    (machine (BeyondDS.tup [nField,b,nativeAddress nonce gate r true]))

abbrev PadArgs := Str × Str × Str × Row × Str × Str

theorem poly_nativePad (M : Str → Str) (hM : Poly M) :
    Poly (fun p : PadArgs => nativePad M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativePad
  have hl : Poly (fun p : PadArgs =>
      BeyondDS.tup [p.1, p.2.2.2.2.1, nativeAddress p.2.1 p.2.2.1 p.2.2.2.1 false]) := by fun_prop
  have hr : Poly (fun p : PadArgs =>
      BeyondDS.tup [p.1, p.2.2.2.2.2, nativeAddress p.2.1 p.2.2.1 p.2.2.2.1 true]) := by fun_prop
  exact Poly.comp (f := fun x : Str × Str => TwoKeyTree.rawXor x.1 x.2) TwoKeyTree.poly_rawXor (Poly.pair (Poly.comp hM hl) (Poly.comp hM hr))

theorem rawXor_ofFn {n : ℕ} (a b : Label n) :
    TwoKeyTree.rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (xorLabel a b) := by
  apply List.ext_getElem
  · simp [TwoKeyTree.rawXor]
  · intro i hi hj
    simp [TwoKeyTree.rawXor,xorLabel]

def nativeRow (nField a b : Str) : Row :=
  let n := BeyondDS.decNat nField
  (a.getD n false,b.getD n false)

@[fun_prop] theorem poly_nativeRow : Poly (fun p : Str × Str × Str => nativeRow p.1 p.2.1 p.2.2) := by
  unfold nativeRow
  fun_prop

/-- Evaluate a packed gate using the two active input labels. Padding a short
row makes this program agree with the total decoded evaluator even on short words. -/
def nativeEvalRow (machine : Str → Str) (nField nonce gate table a b : Str) : Str :=
  let n := BeyondDS.decNat nField
  let r := nativeRow nField a b
  let masked := sliceWidth (false::nField) table ((n+1)*rowNumber r) (n+1)
  TwoKeyTree.rawXor masked (nativePad machine nField nonce gate r a b)

abbrev RowArgs := Str × Str × Str × Str × Str × Str

theorem poly_nativeEvalRow (M : Str → Str) (hM : Poly M) :
    Poly (fun p : RowArgs => nativeEvalRow M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativeEvalRow
  dsimp only
  let r (p : RowArgs) := nativeRow p.1 p.2.2.2.2.1 p.2.2.2.2.2
  have hm : Poly (fun p : RowArgs => sliceWidth (false::p.1) p.2.2.2.1
      ((BeyondDS.decNat p.1+1)*rowNumber (r p)) (BeyondDS.decNat p.1+1)) := by unfold r; fun_prop
  have harg : Poly (fun p : RowArgs =>
      (p.1,p.2.1,p.2.2.1,r p,p.2.2.2.2.1,p.2.2.2.2.2)) := by unfold r; fun_prop
  exact Poly.comp (f := fun x : Str × Str => TwoKeyTree.rawXor x.1 x.2) TwoKeyTree.poly_rawXor (Poly.pair hm (Poly.comp (poly_nativePad M hM) harg))

theorem nativeEvalRow_length (M : Str → Str) (nField nonce gate table a b : Str) :
    (nativeEvalRow M nField nonce gate table a b).length ≤ nField.length+1 := by
  have h := sliceWidth_le (false::nField) table
    ((BeyondDS.decNat nField+1)*rowNumber (nativeRow nField a b)) (BeyondDS.decNat nField+1)
  have hlen : (nativeEvalRow M nField nonce gate table a b).length ≤ BeyondDS.decNat nField+1 := by
    simp only [nativeEvalRow, TwoKeyTree.rawXor, List.length_map, List.length_zip]
    exact (Nat.min_le_left _ _).trans h
  exact hlen.trans (Nat.succ_le_succ (BeyondDS.decNat_le_length nField))

theorem nativeRow_exact (nField a b : Str) :
    nativeRow nField a b = row (readLabel (BeyondDS.decNat nField+1) a)
      (readLabel (BeyondDS.decNat nField+1) b) := rfl

theorem nativeEvalRow_exact (F : PRFFamily) (nField nonce : Str) (j : ℕ) (table a b : Str) :
    let n := BeyondDS.decNat nField
    nativeEvalRow (prfWord F) nField nonce (encNat j) table a b =
      List.ofFn (evalTable (F n) nonce j ((tableBits (n+1)).symm (readLabel (4*(n+1)) table))
        (readLabel (n+1) a) (readLabel (n+1) b)) := by
  let n := BeyondDS.decNat nField
  let r := nativeRow nField a b
  let a' := readLabel (n+1) a
  let b' := readLabel (n+1) b
  let T := (tableBits (n+1)).symm (readLabel (4*(n+1)) table)
  have hr : r = row a' b' := rfl
  have hp : nativePad (prfWord F) nField nonce (encNat j) r a b =
      List.ofFn (pad (F n) nonce j a' b') := by
    unfold nativePad
    rw [prfWord_args, prfWord_args, rawXor_ofFn]
    rfl
  have hm : sliceWidth (false::nField) table ((n+1)*rowNumber r) (n+1) = List.ofFn (T r) := by
    rw [sliceWidth_exact _ _ _ _ (by simpa [n] using (BeyondDS.decNat_le_length nField))]
    congr 1
    funext i
    simp [T,tableBits_symm_index,readLabel,Nat.add_comm]
  change TwoKeyTree.rawXor (sliceWidth (false::nField) table ((n+1)*rowNumber r) (n+1))
      (nativePad (prfWord F) nField nonce (encNat j) r a b) = _
  rw [hm,hp,rawXor_ofFn,hr]
  rfl

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

abbrev EvalGateArg := Str × Str × Str × Str × ℕ × ℕ

def evalStep (M : Str → Str) (p : List Str × EvalGateArg) : List Str :=
  p.1 ++ [nativeEvalRow M p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    (p.1.getD p.2.2.2.2.2.1 []) (p.1.getD p.2.2.2.2.2.2 [])]

private theorem poly_evalStep (M : Str → Str) (hM : Poly M) :
    Poly (evalStep M) := by
  unfold evalStep
  let rowArgs (p : List Str × EvalGateArg) : RowArgs :=
    (p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,
      p.1.getD p.2.2.2.2.2.1 [],p.1.getD p.2.2.2.2.2.2 [])
  have hrow : Poly rowArgs := by unfold rowArgs; fun_prop
  have hv := Poly.comp (poly_nativeEvalRow M hM) hrow
  exact Poly.comp Poly.list_append (Poly.pair Poly.fst
    (Poly.comp Poly.list_cons (Poly.pair hv (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))

private theorem evalStep_bound (M : Str → Str) (w : List Str) (g : EvalGateArg) :
    (enc (evalStep M (w,g))).length ≤ (enc w).length + 7*(2*(enc g).length+1) := by
  have hwidth : g.1.length ≤ (enc g).length := by
    change g.1.length ≤ (encodePair (encodeList encodeBool) _ g).length
    rw [encodePair_length, BooleanLists.length]
    omega
  have hl := nativeEvalRow_length M g.1 g.2.1 g.2.2.1 g.2.2.2.1
    (w.getD g.2.2.2.2.1 []) (w.getD g.2.2.2.2.2 [])
  change (encodeList (encodeList encodeBool) (w ++
    [nativeEvalRow M g.1 g.2.1 g.2.2.1 g.2.2.2.1
      (w.getD g.2.2.2.2.1 []) (w.getD g.2.2.2.2.2 [])])).length ≤
      (encodeList (encodeList encodeBool) w).length + 7*(2*(enc g).length+1)
  rw [EncodedList.append,List.length_append,EncodedList.cons_length,EncodedList.nil, List.length_nil,
    BooleanLists.length]
  omega

theorem poly_evalFold (M : Str → Str) (hM : Poly M) :
    Poly (fun p : List EvalGateArg × List Str => p.1.foldl (fun w g => evalStep M (w,g)) p.2) :=
  ⟨(poly_evalStep M hM).program.listFoldLinear
    (([],[],[],[],0,0) : EvalGateArg) 7 (evalStep_bound M)⟩

private theorem getD_map_total {α β : Type} (f : α → β) (as : List α) (z : α) (i : ℕ) :
    (as.map f).getD i (f z) = f (as.getD i z) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases as[i]? <;> rfl

/-- Bridge the exact native gate-stack fold to the semantic public evaluator. -/
theorem fold_evalStep_exact (F : PRFFamily) (nField nonce : Str) (number : ℕ)
    (wiring : List (ℕ × ℕ)) (rawTables : List Str) (old : List Str)
    (h : rawTables.length = wiring.length) :
    let n := BeyondDS.decNat nField
    let jobs : List EvalGateArg := (wiring.zip rawTables).mapIdx
      (fun i (w,t) => (nField,nonce,encNat (number+i),t,w.1,w.2))
    let ts := rawTables.map (fun t => (tableBits (n+1)).symm (readLabel (4*(n+1)) t))
    (jobs.foldl (fun w g => evalStep (prfWord F) (w,g)) old).map (readLabel (n+1)) =
      evalTables (F n) nonce number wiring ts (old.map (readLabel (n+1))) := by
  induction wiring generalizing rawTables old number with
  | nil => have := List.length_eq_zero_iff.mp h; subst rawTables; rfl
  | cons w ws ih =>
    rcases rawTables with _ | ⟨t,ts⟩
    · simp at h
    rcases w with ⟨l,r⟩
    have he : ∀ j, number+(j+1) = number+1+j := by intro j; omega
    simp only [List.zip_cons_cons, List.mapIdx_cons, List.map_cons, evalTables,
      List.foldl_cons,List.length_cons] at h ⊢
    simp only [Nat.add_zero]
    have hfun :
        (fun i (p : (ℕ × ℕ) × Str) =>
          ((nField,nonce,encNat (number+(i+1)),p.2,p.1.1,p.1.2) : EvalGateArg)) =
        (fun i (p : (ℕ × ℕ) × Str) =>
          ((nField,nonce,encNat (number+1+i),p.2,p.1.1,p.1.2) : EvalGateArg)) := by
      funext i p
      rw [he i]
    rw [hfun]
    have hinv := ih (number+1) ts (evalStep (prfWord F)
      (old,(nField,nonce,encNat number,t,l,r))) (Nat.succ.inj h)
    rw [hinv]
    congr 1
    unfold evalStep
    rw [List.map_append,List.map_singleton,nativeEvalRow_exact]
    have hz : readLabel (BeyondDS.decNat nField+1) [] = fun _ => false := rfl
    rw [← hz, getD_map_total, getD_map_total]
    congr 2
    simpa using readLabel_ofFn_append
      (evalTable (F (BeyondDS.decNat nField)) nonce number
        ((tableBits (BeyondDS.decNat nField+1)).symm (readLabel (4*(BeyondDS.decNat nField+1)) t))
        (readLabel (BeyondDS.decNat nField+1) (old.getD l []))
        (readLabel (BeyondDS.decNat nField+1) (old.getD r []))) []

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

/-- Read one packed table, retaining a short final row on malformed input. -/
def tableSlice (stride : ℕ) (data : Str) (i : ℕ) : Str :=
  (data.drop (stride*i)).take stride

@[fun_prop] theorem poly_tableSlice : Poly (fun p : ℕ × Str × ℕ =>
    tableSlice p.1 p.2.1 p.2.2) := by
  unfold tableSlice
  have hd : Poly (fun p : ℕ × Str × ℕ => p.2.1.drop (p.1*p.2.2)) :=
    Poly.comp poly_drop (Poly.pair (by fun_prop) (by fun_prop))
  exact Poly.comp poly_take (Poly.pair hd Poly.fst)

theorem rawReadTables_exact (n count : ℕ) (raw : Str) :
    ((List.range count).map (fun i => tableSlice (4*n) raw i)).map
      (fun t => (tableBits n).symm (readLabel (4*n) t)) =
      readTables n count raw := by
  have ht (l : Str) : readLabel (4*n) (l.take (4*n)) = readLabel (4*n) l := by
    funext i
    simp [readLabel,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt i.isLt]
  induction count generalizing raw with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ_eq_map,List.map_cons,List.map_map,readTables]
    have hhead : readLabel (4*n) (tableSlice (4*n) raw 0) = readLabel (4*n) raw := by
      simpa [tableSlice] using ht raw
    have htail (i : ℕ) : tableSlice (4*n) raw (i+1) =
        tableSlice (4*n) (raw.drop (4*n)) i := by
      simp [tableSlice, List.drop_drop, Nat.mul_succ, Nat.add_comm]
    simp only [hhead, Function.comp_def, htail]
    change (tableBits n).symm (readLabel (4*n) raw) ::
        ((List.range k).map (fun i => (tableBits n).symm
          (readLabel (4*n) (tableSlice (4*n) (raw.drop (4*n)) i)))) = _
    congr 1
    simpa only [List.map_map, Function.comp_def] using ih (raw.drop (4*n))

def nativeJobs (nField nonce raw : Str) (wiring : List (ℕ × ℕ)) : List EvalGateArg :=
  let stride := 4*(BeyondDS.decNat nField+1)
  let clock := wiring.map (fun _ => false)
  wiring.mapIdx (fun i (r : ℕ × ℕ) =>
    (nField,nonce,boundedReplicate clock i true ++ [false],tableSlice stride raw i,r.1,r.2))

abbrev JobsArgs := Str × Str × Str × List (ℕ × ℕ)
abbrev JobItem := JobsArgs × ((ℕ × ℕ) × ℕ)

theorem poly_nativeJobs : Poly (fun p : JobsArgs =>
    nativeJobs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeJobs
  dsimp only
  apply FixedTopology.poly_mapIdx_native
  · have hclock : Poly (fun p : JobItem => p.1.2.2.2.map (fun _ => false)) :=
      Poly.list_map (f := fun _ _ => false)
        (OAI.MetricKMedian.Binary.Automatic.Poly.const false) (by fun_prop)
    have hrep : Poly (fun p : JobItem => boundedReplicate (p.1.2.2.2.map (fun _ => false)) p.2.2 true) :=
      Poly.comp (f := fun p : Str × ℕ × Bool => boundedReplicate p.1 p.2.1 p.2.2)
        poly_boundedReplicate (Poly.pair hclock (Poly.pair
          (by fun_prop : Poly (fun p : JobItem => p.2.2))
          (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
    have hunary : Poly (fun p : JobItem => boundedReplicate (p.1.2.2.2.map (fun _ => false)) p.2.2 true ++ [false]) :=
      Poly.comp Poly.list_append (Poly.pair hrep (OAI.MetricKMedian.Binary.Automatic.Poly.const [false]))
    have ht : Poly (fun p : JobItem => tableSlice (4*(BeyondDS.decNat p.1.1+1)) p.1.2.2.1 p.2.2) := by fun_prop
    exact Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair hunary
        (Poly.pair ht (Poly.pair (by fun_prop) (by fun_prop)))))
  · fun_prop

theorem nativeJobs_exact (nField nonce raw : Str) (wiring : List (ℕ × ℕ)) :
    nativeJobs nField nonce raw wiring =
      (wiring.zip ((List.range wiring.length).map
          (fun i => tableSlice (4*(BeyondDS.decNat nField+1)) raw i))).mapIdx
        (fun i (w,t) => (nField,nonce,encNat i,t,w.1,w.2)) := by
  unfold nativeJobs
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < wiring.length := by simpa using hi
    have hclock : i ≤ (wiring.map (fun _ => false)).length := by simp; omega
    simp only [List.getElem_mapIdx, List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [boundedReplicate_of_le _ _ _ hclock]
    rfl

/-- The native table evaluator produces the same decoded label tape, even if the input
labels or the packed table data are short and require default-false padding. -/
theorem nativeTableEval_exact (F : PRFFamily) (nField nonce raw : Str)
    (wiring : List (ℕ × ℕ)) (inputs : List Str) :
    let n := BeyondDS.decNat nField
    ((nativeJobs nField nonce raw wiring).foldl (fun w g => evalStep (prfWord F) (w,g)) inputs).map
      (readLabel (n+1)) =
      evalTables (F n) nonce 0 wiring (readTables (n+1) wiring.length raw)
        (inputs.map (readLabel (n+1))) := by
  rw [nativeJobs_exact]
  have h := fold_evalStep_exact F nField nonce 0 wiring
    ((List.range wiring.length).map (fun i => tableSlice (4*(BeyondDS.decNat nField+1)) raw i))
    inputs (by simp)
  simpa only [Nat.zero_add,rawReadTables_exact] using h

def nativeOutputs (nField : Str) (labels : List Str) (outs : List ℕ) (masks : Str) : Str :=
  (outs.zip masks).map fun (j,b) =>
    xor ((labels.getD j []).getD (BeyondDS.decNat nField) false) b

@[fun_prop] theorem poly_nativeOutputs : Poly (fun p : Str × List Str × List ℕ × Str =>
    nativeOutputs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeOutputs
  have hi : Poly (fun a : (Str × List Str × List ℕ × Str) × (ℕ × Bool) =>
      ((a.1.2.1.getD a.2.1 []).getD (BeyondDS.decNat a.1.1) false,a.2.2)) := by fun_prop
  have hx : Poly (fun q : Bool × Bool => xor q.1 q.2) :=
    ⟨OAI.MetricKMedian.Binary.PolyProgram.boolXor⟩
  exact Poly.list_map (f := fun (p : Str × List Str × List ℕ × Str) (z : ℕ × Bool) =>
    xor ((p.2.1.getD z.1 []).getD (BeyondDS.decNat p.1) false) z.2)
    (Poly.comp (f := fun q : Bool × Bool => xor q.1 q.2) hx hi) (Poly.comp Poly.list_zip (by fun_prop))

theorem nativeOutputs_exact (nField : Str) (labels : List Str) (outs : List ℕ) (masks : Str) :
    nativeOutputs nField labels outs masks =
      evalOutputs (labels.map (readLabel (BeyondDS.decNat nField+1))) outs masks := by
  apply List.map_congr_left
  intro p hp
  have h (j : ℕ) : (labels.map (readLabel (BeyondDS.decNat nField+1))).getD j (fun _ => false) =
      readLabel (BeyondDS.decNat nField+1) (labels.getD j []) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases labels[j]? <;> rfl
  dsimp only
  rw [h]
  rfl

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

def nativeWidth (n ell s length : ℕ) : ℕ :=
  (length-(n+4*(n+1)*(s*(2*ell+s+2)))) / (4*(n+1)*(ell+s+1)+1)

@[fun_prop] theorem poly_nativeWidth : Poly (fun p : ℕ × ℕ × ℕ × ℕ =>
    nativeWidth p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeWidth
  fun_prop

theorem nativeWidth_exact (n ell s length : ℕ) :
    nativeWidth n ell s length = FixedTopology.decodeOutputWidth n ell s length := by
  simp [nativeWidth,FixedTopology.decodeOutputWidth,FixedTopology.baseGateCount_closedForm]

theorem nativeWidth_le (n ell s length : ℕ) : nativeWidth n ell s length ≤ length :=
  (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

def nativeTopology (clock : Str) (ell s m : ℕ) : List (ℕ × ℕ) × List ℕ :=
  let z := (boundedRange clock m).map (fun _ => (0 : ℕ))
  let r := FixedTopology.nativePlan clock ell s [] z
  (r.1.map (fun q => (q.1,q.2.1)),r.2)

@[fun_prop] theorem poly_nativeTopology : Poly (fun p : Str × ℕ × ℕ × ℕ =>
    nativeTopology p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeTopology
  dsimp only
  have h : Poly (fun p : Str × ℕ × ℕ × ℕ => (boundedRange p.1 p.2.2.2).map (fun _ => (0 : ℕ))) :=
    Poly.list_map (f := fun _ _ => 0) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) (by fun_prop)
  have hargs : Poly (fun p : Str × ℕ × ℕ × ℕ =>
      (p.1,p.2.1,p.2.2.1,([] : List (ℕ × ℕ)),
        (boundedRange p.1 p.2.2.2).map (fun _ => (0 : ℕ)))) :=
    Poly.pair Poly.fst (Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const []) h)))
  have hp := Poly.comp FixedTopology.poly_nativePlan hargs
  have hm : Poly (fun p : List FixedTopology.GateCode => p.map (fun g => (g.1,g.2.1))) :=
    Poly.list_map (f := fun (_ : List FixedTopology.GateCode) g => (g.1,g.2.1))
      (by fun_prop) Poly.identity
  exact Poly.pair (Poly.comp hm (Poly.comp Poly.fst hp)) (Poly.comp Poly.snd hp)

theorem nativeTopology_exact (clock : Str) (ell s m : ℕ)
    (he : ell ≤ clock.length) (hs : s ≤ clock.length) (hm : m ≤ clock.length) :
    nativeTopology clock ell s m = publicTopology ell s m := by
  have hz : (boundedRange clock m).map (fun _ => (0 : ℕ)) = List.replicate m 0 := by
    simp [boundedRange_of_le _ _ hm,List.map_const']
  unfold nativeTopology
  rw [hz]
  have h := FixedTopology.nativePlan_exact clock ell s ⟨[],List.replicate m 0⟩ he hs
  have heq := congrArg FixedTopology.sameTopology h
  simpa [publicTopology, FixedTopology.sameTopology, FixedTopology.shape, List.map_map,
    Function.comp_def, FixedTopology.interpret] using heq

def nativeEvalData (M : Str → Str) (nField clock ciphertext : Str) (ell s : ℕ) (labels : List Str) : Str :=
  let n := BeyondDS.decNat nField
  let m := nativeWidth n ell s ciphertext.length
  let topology := nativeTopology clock ell s m
  let nonce := ciphertext.take n
  let raw := ciphertext.drop n
  let jobs := nativeJobs nField nonce raw topology.1
  let tape := jobs.foldl (fun w g => evalStep M (w,g)) labels
  nativeOutputs nField tape topology.2 (raw.drop (4*(n+1)*topology.1.length))

abbrev EvalData := Str × Str × Str × ℕ × ℕ × List Str

theorem poly_nativeEvalData (M : Str → Str) (hm : Poly M) :
    Poly (fun p : EvalData =>
      nativeEvalData M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativeEvalData
  dsimp only
  let n (p : EvalData) := BeyondDS.decNat p.1
  let top (p : EvalData) := nativeTopology p.2.1 p.2.2.2.1 p.2.2.2.2.1
    (nativeWidth (n p) p.2.2.2.1 p.2.2.2.2.1 p.2.2.1.length)
  let raw (p : EvalData) := p.2.2.1.drop (n p)
  have htop : Poly top := by unfold top n; fun_prop
  have hnpoly : Poly n := Poly.comp BeyondDS.poly_decNat Poly.fst
  have hct : Poly (fun p : EvalData => p.2.2.1) := by fun_prop
  have hraw : Poly raw := Poly.comp poly_drop (Poly.pair hct hnpoly)
  have hn : Poly (fun p : EvalData => p.2.2.1.take (n p)) :=
    Poly.comp poly_take (Poly.pair hct hnpoly)
  have hj : Poly (fun p : EvalData => nativeJobs p.1 (p.2.2.1.take (n p)) (raw p) (top p).1) :=
    Poly.comp poly_nativeJobs (Poly.pair Poly.fst
      (Poly.pair hn (Poly.pair hraw (Poly.comp Poly.fst htop))))
  have hf := Poly.comp (poly_evalFold M hm) (Poly.pair hj (by
    fun_prop : Poly (fun p : EvalData => p.2.2.2.2.2)))
  have htopl : Poly (fun p : EvalData => (top p).1.length) :=
    Poly.comp Poly.list_length (Poly.comp Poly.fst htop)
  have hstep : Poly (fun z : ℕ × ℕ => 4*(z.1+1)*z.2) := by fun_prop
  have hcut : Poly (fun p : EvalData => (raw p).drop (4*(n p+1)*(top p).1.length)) :=
    Poly.comp poly_drop (Poly.pair hraw (Poly.comp hstep (Poly.pair hnpoly htopl)))
  have hp : Poly (fun p : EvalData =>
      (p.1,(nativeJobs p.1 (p.2.2.1.take (n p)) (raw p) (top p).1).foldl
        (fun w g => evalStep M (w,g)) p.2.2.2.2.2,
        (top p).2,(raw p).drop (4*(n p+1)*(top p).1.length))) :=
    Poly.pair Poly.fst (Poly.pair hf (Poly.pair (Poly.comp Poly.snd htop) hcut))
  exact Poly.comp (f := fun p : Str × List Str × List ℕ × Str =>
      nativeOutputs p.1 p.2.1 p.2.2.1 p.2.2.2) poly_nativeOutputs hp

theorem nativeEvalData_exact (F : PRFFamily) (nField clock ct : Str) (ell s : ℕ) (labels : List Str)
    (he : ell ≤ clock.length) (hs : s ≤ clock.length) (hc : ct.length ≤ clock.length) :
    nativeEvalData (prfWord F) nField clock ct ell s labels =
      evalBits (F (BeyondDS.decNat nField)) ell s (labels.map (readLabel (BeyondDS.decNat nField+1))) ct := by
  let n := BeyondDS.decNat nField
  let m := nativeWidth n ell s ct.length
  let top := publicTopology ell s m
  have hm : m ≤ clock.length := (nativeWidth_le n ell s ct.length).trans hc
  unfold nativeEvalData
  dsimp only
  rw [nativeTopology_exact _ _ _ _ he hs hm]
  let nonce := ct.take n
  let raw := ct.drop n
  have hfold := nativeTableEval_exact F nField nonce raw top.1 labels
  rw [nativeOutputs_exact]
  change evalOutputs (((nativeJobs nField nonce raw top.1).foldl (fun w g => evalStep (prfWord F) (w,g)) labels).map
      (readLabel (n+1))) top.2 (raw.drop (4*(n+1)*top.1.length)) = _
  rw [hfold]
  unfold evalBits
  change evalOutputs (evalTables (F n) nonce 0 top.1 (readTables (n+1) top.1.length raw)
      (labels.map (readLabel (n+1)))) top.2 (raw.drop (4*(n+1)*top.1.length)) = _
  simp only [top,m,nativeWidth_exact]
  rfl

private def field (k : ℕ) (w : Str) : Str := (BeyondDS.untup w).getD k []

private theorem poly_field (k : ℕ) : Poly (field k) := by unfold field; fun_prop

private def fromInput (k : ℕ) (w : Str) : Str := field k (field 1 w)

private theorem poly_fromInput (k : ℕ) : Poly (fromInput k) :=
  Poly.comp (f := field k) (g := field 1) (poly_field k) (poly_field 1)

private def evalArgs (w : Str) : EvalData :=
  (fromInput 0 w,fromInput 1 w++fromInput 2 w++field 0 w,field 0 w,
    BeyondDS.decNat (fromInput 1 w),BeyondDS.decNat (fromInput 2 w),BeyondDS.untup (fromInput 3 w))

private theorem poly_evalArgs : Poly evalArgs := by
  have hscope : Poly (fun w => fromInput 1 w++fromInput 2 w) :=
    Poly.comp Poly.list_append (Poly.pair (poly_fromInput 1) (poly_fromInput 2))
  have hclock : Poly (fun w => fromInput 1 w++fromInput 2 w++field 0 w) :=
    Poly.comp Poly.list_append (Poly.pair hscope (poly_field 0))
  have he : Poly (fun w => BeyondDS.decNat (fromInput 1 w)) :=
    Poly.comp BeyondDS.poly_decNat (poly_fromInput 1)
  have hs : Poly (fun w => BeyondDS.decNat (fromInput 2 w)) :=
    Poly.comp BeyondDS.poly_decNat (poly_fromInput 2)
  have ht : Poly (fun w => BeyondDS.untup (fromInput 3 w)) :=
    Poly.comp poly_untup (poly_fromInput 3)
  exact Poly.pair (poly_fromInput 0) (Poly.pair hclock (Poly.pair (poly_field 0)
    (Poly.pair he (Poly.pair hs ht))))

def nativeEvalMachine (M : Str → Str) (w : Str) : Str :=
  let p := evalArgs w
  nativeEvalData M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem poly_nativeEvalMachine (M : Str → Str) (hM : Poly M) : Poly (nativeEvalMachine M) :=
  Poly.comp (f := fun p : EvalData =>
    nativeEvalData M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (g := evalArgs) (poly_nativeEvalData M hM) poly_evalArgs

/-- Uniform TM2 runtime of the construction's evaluation algorithm, given a single
uniform polynomial-time machine for the mask function family. -/
theorem publicScheme_eval_runtime (F : PRFFamily) (hF : Poly (prfWord F)) :
    PolyTimeOn (fun a : Str × Str => BeyondDS.tup [a.1,a.2])
      (fun a => (publicScheme F).eval a.1 a.2) := by
  refine ⟨nativeEvalMachine (prfWord F), NativeTupleMachines.raw_of_poly
    (poly_nativeEvalMachine (prfWord F) hF), ?_⟩
  intro a
  change nativeEvalMachine (prfWord F) (BeyondDS.tup [a.1,a.2]) = bitsEval F a.1 a.2
  unfold nativeEvalMachine evalArgs fromInput field bitsEval
  rw [BeyondDS.untup_tup_checked]
  let fs := BeyondDS.untup a.2
  let n := fs.getD 0 []
  let ell := fs.getD 1 []
  let s := fs.getD 2 []
  let labels := BeyondDS.untup (fs.getD 3 [])
  change nativeEvalData (prfWord F) n (ell ++ s ++ a.1) a.1 (BeyondDS.decNat ell)
    (BeyondDS.decNat s) labels = bitsEvalUsing F _ _ _ _ _
  rw [nativeEvalData_exact]
  · rfl
  · have h := BeyondDS.decNat_le_length ell; simp; omega
  · have h := BeyondDS.decNat_le_length s; simp; omega
  · simp; omega

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

def nativeFullWire (nField raw internal : Str) (ell j : ℕ) (b : Bool) : Str :=
  if j < ell then nativeWire nField raw j b else nativeWire nField internal (j-ell) b

@[fun_prop] theorem poly_nativeFullWire : Poly (fun p : Str × Str × Str × ℕ × ℕ × Bool =>
    nativeFullWire p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativeFullWire
  fun_prop

theorem nativeFullWire_exact (nField raw internal : Str) (ell j : ℕ) (b : Bool) :
    nativeFullWire nField raw internal ell j b =
      List.ofFn (wireLabel (fullKey (BeyondDS.decNat nField) ell raw internal j) b) := by
  by_cases h : j < ell <;> simp [nativeFullWire,fullKey,h,nativeWire_exact]

def nativeFlip (nField raw internal : Str) (ell j : ℕ) : Bool :=
  (nativeFullWire nField raw internal ell j false).getD (BeyondDS.decNat nField) false

@[fun_prop] theorem poly_nativeFlip : Poly (fun p : Str × Str × Str × ℕ × ℕ =>
    nativeFlip p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold nativeFlip
  fun_prop

theorem nativeFlip_exact (nField raw internal : Str) (ell j : ℕ) :
    nativeFlip nField raw internal ell j = (fullKey (BeyondDS.decNat nField) ell raw internal j).flip := by
  rw [nativeFlip,nativeFullWire_exact]
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw internal j
  change (List.ofFn (wireLabel K false)).getD n false = K.flip
  have hread : readLabel (n+1) (List.ofFn (wireLabel K false)) = wireLabel K false := by
    simpa only [List.append_nil] using readLabel_ofFn_append (wireLabel K false) []
  have h := congrArg (@color n) hread
  change (List.ofFn (wireLabel K false)).getD n false = color (wireLabel K false) at h
  rw [h,wireLabel_color]
  simp

@[fun_prop] theorem poly_gateTruth : Poly (fun p : FixedTopology.GateCode × Bool × Bool =>
    (FixedTopology.interpret p.1).table p.2.1 p.2.2) := by
  unfold FixedTopology.interpret
  dsimp only
  fun_prop

abbrev RealContext := Str × Str × Str × ℕ × Str

def nativeRealRow (M : Str → Str) (context : RealContext)
    (gate : Str) (out : ℕ) (g : FixedTopology.GateCode) (r : Row) : Str :=
  let nField := context.1
  let raw := context.2.1
  let coin := context.2.2.1
  let ell := context.2.2.2.1
  let nonce := context.2.2.2.2
  let a := xor r.1 (nativeFlip nField raw coin ell g.1)
  let b := xor r.2 (nativeFlip nField raw coin ell g.2.1)
  let o := (FixedTopology.interpret g).table a b
  let ka := nativeFullWire nField raw coin ell g.1 a
  let kb := nativeFullWire nField raw coin ell g.2.1 b
  let ko := nativeFullWire nField raw coin ell out o
  TwoKeyTree.rawXor ko (nativePad M nField nonce gate r ka kb)

abbrev RealRowArgs := RealContext × Str × ℕ × FixedTopology.GateCode × Row

private theorem poly_nativeRealRow (M : Str → Str) (hm : Poly M) :
    Poly (fun p : RealRowArgs => nativeRealRow M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold nativeRealRow
  dsimp only
  let flip1 (p : RealRowArgs) := nativeFlip p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.2.2.1.1
  let flip2 (p : RealRowArgs) := nativeFlip p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.2.2.1.2.1
  let a (p : RealRowArgs) := xor p.2.2.2.2.1 (flip1 p)
  let b (p : RealRowArgs) := xor p.2.2.2.2.2 (flip2 p)
  let ka (p : RealRowArgs) := nativeFullWire p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.2.2.1.1 (a p)
  let kb (p : RealRowArgs) := nativeFullWire p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.2.2.1.2.1 (b p)
  let o (p : RealRowArgs) := (FixedTopology.interpret p.2.2.2.1).table (a p) (b p)
  let ko (p : RealRowArgs) := nativeFullWire p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.2.1 (o p)
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) := ⟨PolyProgram.boolXor⟩
  have ha : Poly a := by
    unfold a
    have hf : Poly flip1 := by unfold flip1; fun_prop
    exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2) hx (Poly.pair (by fun_prop) hf)
  have hb : Poly b := by
    unfold b
    have hf : Poly flip2 := by unfold flip2; fun_prop
    exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2) hx (Poly.pair (by fun_prop) hf)
  have hka : Poly ka := by
    unfold ka
    exact Poly.comp poly_nativeFullWire (Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
      (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) ha)))))
  have hkb : Poly kb := by
    unfold kb
    exact Poly.comp poly_nativeFullWire (Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
      (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) hb)))))
  have ho : Poly o := Poly.comp poly_gateTruth (Poly.pair (by fun_prop) (Poly.pair ha hb))
  have hko : Poly ko := by
    unfold ko
    exact Poly.comp poly_nativeFullWire (Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
      (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) ho)))))
  have hpArgs : Poly (fun p : RealRowArgs => (p.1.1,p.1.2.2.2.2,p.2.1,p.2.2.2.2,ka p,kb p)) :=
    Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
      (Poly.pair (by fun_prop) (Poly.pair hka hkb))))
  have hp := Poly.comp (poly_nativePad M hm) hpArgs
  exact Poly.comp (f := fun p : Str × Str => TwoKeyTree.rawXor p.1 p.2)
    TwoKeyTree.poly_rawXor (Poly.pair hko hp)

theorem nativeRealRow_exact (F : PRFFamily) (nField raw coin : Str) (ell : ℕ) (nonce : Str)
    (i out : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coin
    let G := FixedTopology.interpret g
    nativeRealRow (prfWord F) (nField,raw,coin,ell,nonce) (encNat i) out g r =
      List.ofFn (realTable (F n) nonce i (K G.left) (K G.right) (K out) G.table r) := by
  unfold nativeRealRow
  simp only [nativeFlip_exact,nativeFullWire_exact]
  unfold nativePad
  rw [prfWord_args,prfWord_args,rawXor_ofFn,rawXor_ofFn]
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coin
  let a := xor r.1 (K g.1).flip
  let b := xor r.2 (K g.2.1).flip
  have hr : row (wireLabel (K g.1) a) (wireLabel (K g.2.1) b) = r := by
    rcases r with ⟨x,y⟩
    have hx : xor (xor x (K g.1).flip) (K g.1).flip = x := by
      cases x <;> cases (K g.1).flip <;> rfl
    have hy : xor (xor y (K g.2.1).flip) (K g.2.1).flip = y := by
      cases y <;> cases (K g.2.1).flip <;> rfl
    simp [row,a,b,hx,hy]
  have hseed (z : Label (n+1)) : readLabel n (List.ofFn z) = seed z := by
    have hread : readLabel (n+1) (List.ofFn z) = z := by
      simpa only [List.append_nil] using readLabel_ofFn_append z []
    exact congrArg (@seed n) hread
  have ha := hseed (wireLabel (K g.1) a)
  have hb := hseed (wireLabel (K g.2.1) b)
  change List.ofFn (xorLabel (wireLabel (K out) ((FixedTopology.interpret g).table a b))
    (xorLabel (F n (readLabel n (List.ofFn (wireLabel (K g.1) a))) (nativeAddress nonce (encNat i) r false))
      (F n (readLabel n (List.ofFn (wireLabel (K g.2.1) b))) (nativeAddress nonce (encNat i) r true)))) = _
  rw [ha,hb]
  unfold realTable pad
  change _ = List.ofFn (xorLabel (wireLabel (K out) ((FixedTopology.interpret g).table a b))
    (xorLabel (F n (seed (wireLabel (K g.1) a)) (padAddress nonce i (row (wireLabel (K g.1) a) (wireLabel (K g.2.1) b)) false))
      (F n (seed (wireLabel (K g.2.1) b)) (padAddress nonce i (row (wireLabel (K g.1) a) (wireLabel (K g.2.1) b)) true))))
  rw [hr]
  rfl

def nativeRealTable (M : Str → Str) (context : RealContext)
    (gate : Str) (out : ℕ) (g : FixedTopology.GateCode) : Str :=
  rows.flatMap (nativeRealRow M context gate out g)

abbrev RealTableArgs := RealContext × Str × ℕ × FixedTopology.GateCode

theorem poly_nativeRealTable (M : Str → Str) (hm : Poly M) :
    Poly (fun p : RealTableArgs => nativeRealTable M p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeRealTable
  exact Poly.list_flatMap (f := fun (p : RealTableArgs) r =>
      nativeRealRow M p.1 p.2.1 p.2.2.1 p.2.2.2 r) (by
    have hargs : Poly (fun x : RealTableArgs × Row =>
        (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) := by fun_prop
    exact Poly.comp (f := fun p : RealRowArgs =>
      nativeRealRow M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (g := fun x : RealTableArgs × Row => (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2))
      (poly_nativeRealRow M hm) hargs) (OAI.MetricKMedian.Binary.Automatic.Poly.const rows)

theorem nativeRealTable_exact (F : PRFFamily) (nField raw coin : Str) (ell : ℕ) (nonce : Str)
    (i out : ℕ) (g : FixedTopology.GateCode) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coin
    let G := FixedTopology.interpret g
    nativeRealTable (prfWord F) (nField,raw,coin,ell,nonce) (encNat i) out g =
      tableWord (realTable (F n) nonce i (K G.left) (K G.right) (K out) G.table) := by
  unfold nativeRealTable
  dsimp only
  rw [tableWord_rows]
  congr 1
  funext r
  exact nativeRealRow_exact F nField raw coin ell nonce i out g r

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

def nativeCircuit (w : Str) : List (ℕ × ℕ) × List ℕ :=
  let fs := BeyondDS.untup w
  let g := (BeyondDS.untup (fs.getD 0 [])).map (fun z =>
    let p := BeyondDS.untup z
    (BeyondDS.decNat (p.getD 0 []),BeyondDS.decNat (p.getD 1 [])))
  (g,(BeyondDS.untup (fs.getD 1 [])).map BeyondDS.decNat)

@[fun_prop] theorem poly_nativeCircuit : Poly nativeCircuit := by
  unfold nativeCircuit
  dsimp only
  have h (i : ℕ) : Poly (fun w : Str => BeyondDS.untup ((BeyondDS.untup w).getD i [])) := by fun_prop
  have hg : Poly (fun z : Str => (BeyondDS.decNat ((BeyondDS.untup z).getD 0 []),
    BeyondDS.decNat ((BeyondDS.untup z).getD 1 []))) := by fun_prop
  exact Poly.pair (Poly.list_map (f := fun (_ : Str) z =>
    (BeyondDS.decNat ((BeyondDS.untup z).getD 0 []),BeyondDS.decNat ((BeyondDS.untup z).getD 1 [])))
    (Poly.comp hg Poly.snd) (h 0))
    (Poly.list_map (f := fun (_ : Str) z => BeyondDS.decNat z)
      (Poly.comp BeyondDS.poly_decNat Poly.snd) (h 1))

theorem nativeCircuit_code (C : RestrictedDec.Circuit) : nativeCircuit C.code = (C.gates,C.outs) := by
  simp [nativeCircuit, RestrictedDec.Circuit.code, List.map_map, Function.comp_def]

private theorem tables_mapIdx {n : ℕ} (F : PRFFunction n) (nonce : Str) (no base : ℕ)
    (K : ℕ → WireKeys n) (gs : List FixedTopology.Gate) :
    realTables F nonce no base K gs =
      gs.mapIdx (fun j g => realTable F nonce (no+j) (K g.left) (K g.right) (K (base+j)) g.table) := by
  induction gs generalizing no base with
  | nil => rfl
  | cons g gs ih =>
    simp only [realTables,ih,List.mapIdx_cons,Nat.add_zero]
    have h (a j : ℕ) : a+1+j = a+(j+1) := by omega
    have hg : (fun j (g : FixedTopology.Gate) =>
        realTable F nonce (no+1+j) (K g.left) (K g.right) (K (base+1+j)) g.table) =
        (fun j g => realTable F nonce (no+(j+1)) (K g.left) (K g.right) (K (base+(j+1))) g.table) := by
      funext j g
      rw [h no j,h base j]
    rw [hg]

def tablePayload (M : Str → Str) (p : RealContext) (gs : List FixedTopology.GateCode) : Str :=
  let clock := gs.map (fun _ => false)
  let ts := gs.mapIdx fun i g => nativeRealTable M p (boundedReplicate clock i true ++ [false])
    (p.2.2.2.1+i) g
  ts.flatten

abbrev PayloadArgs := RealContext × List FixedTopology.GateCode
abbrev PayloadItem := PayloadArgs × (FixedTopology.GateCode × ℕ)

theorem poly_tablePayload (M : Str → Str) (hM : Poly M) :
    Poly (fun p : PayloadArgs => tablePayload M p.1 p.2) := by
  unfold tablePayload
  dsimp only
  have hc : Poly (fun p : PayloadItem => p.1.2.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const false) (by fun_prop)
  have hp : Poly (fun p : PayloadItem =>
      boundedReplicate (p.1.2.map (fun _ => false)) p.2.2 true) :=
    Poly.comp (f := fun q : Str × ℕ × Bool => boundedReplicate q.1 q.2.1 q.2.2)
      poly_boundedReplicate (Poly.pair hc (Poly.pair (by fun_prop : Poly (fun p : PayloadItem => p.2.2))
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  have hq : Poly (fun p : PayloadItem =>
      boundedReplicate (p.1.2.map (fun _ => false)) p.2.2 true ++ [false]) :=
    Poly.comp Poly.list_append (Poly.pair hp (OAI.MetricKMedian.Binary.Automatic.Poly.const [false]))
  have hpArgs : Poly (fun p : PayloadItem => (p.1.1,
      boundedReplicate (p.1.2.map (fun _ => false)) p.2.2 true ++ [false],
      p.1.1.2.2.2.1+p.2.2,p.2.1)) :=
    Poly.pair (by fun_prop) (Poly.pair hq (Poly.pair (by fun_prop) (by fun_prop)))
  have hf := Poly.comp (poly_nativeRealTable M hM) hpArgs
  have hm : Poly (fun p : PayloadArgs => p.2.mapIdx
      (fun i g => nativeRealTable M p.1 (boundedReplicate (p.2.map (fun _ => false)) i true ++ [false])
        (p.1.2.2.2.1+i) g)) :=
    FixedTopology.poly_mapIdx_native _ _ hf Poly.snd
  have hflatten : Poly (List.flatten : List Str → Str) := by
    simpa [List.flatMap_def] using
      (Poly.list_flatMap (f := fun (_ : List Str) (z : Str) => z) (as := id) Poly.snd Poly.identity)
  exact Poly.comp hflatten hm

theorem tablePayload_exact (F : PRFFamily) (nField raw internal : Str) (ell : ℕ) (nonce : Str)
    (gs : List FixedTopology.GateCode) :
    let n := BeyondDS.decNat nField
    tablePayload (prfWord F) (nField,raw,internal,ell,nonce) gs =
      (realTables (F n) nonce 0 ell (fullKey n ell raw internal) (gs.map FixedTopology.interpret)).flatMap
        tableWord := by
  unfold tablePayload
  dsimp only
  rw [tables_mapIdx,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi0 : i < gs.length := by simpa using hi
    have h : i ≤ (gs.map (fun _ => false)).length := by simp; omega
    simp only [List.getElem_mapIdx, List.getElem_map, Nat.zero_add]
    rw [boundedReplicate_of_le _ _ _ h]
    exact nativeRealTable_exact F nField raw internal ell nonce i (ell+i) (getElem gs i hi0)

def nativeRealBits (M : Str → Str) (nField clock raw : Str) (ell s : ℕ)
    (gates : List (ℕ × ℕ)) (outs : List ℕ) (coins : Str) : Str :=
  let n := BeyondDS.decNat nField
  let plan := FixedTopology.nativePlan clock ell s gates outs
  let nonce := coins.take n
  let internal := (coins.drop n).take ((2*n+1)*plan.1.length)
  nonce ++ tablePayload M (nField,raw,internal,ell,nonce) plan.1 ++
    plan.2.map (nativeFlip nField raw internal ell)

abbrev CircArgs := Str × Str × Str × ℕ × ℕ × List (ℕ × ℕ) × List ℕ × Str

theorem poly_nativeRealBits (M : Str → Str) (hM : Poly M) :
    Poly (fun p : CircArgs =>
      nativeRealBits M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold nativeRealBits
  dsimp only
  let n (p : CircArgs) := BeyondDS.decNat p.1
  let coin (p : CircArgs) := p.2.2.2.2.2.2.2
  let plan (p : CircArgs) := FixedTopology.nativePlan p.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
  let nonce (p : CircArgs) := (coin p).take (n p)
  let internal (p : CircArgs) := ((coin p).drop (n p)).take ((2*n p+1)*(plan p).1.length)
  have hn : Poly n := Poly.comp BeyondDS.poly_decNat Poly.fst
  have hc : Poly coin := by unfold coin; fun_prop
  have hp : Poly plan := by
    unfold plan
    have hargs : Poly (fun p : CircArgs =>
      (p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1)) := by fun_prop
    exact Poly.comp FixedTopology.poly_nativePlan hargs
  have hnonce : Poly nonce := Poly.comp poly_take (Poly.pair hc hn)
  have hlen : Poly (fun p : CircArgs => (plan p).1.length) :=
    Poly.comp Poly.list_length (Poly.comp Poly.fst hp)
  have hcalc : Poly (fun q : ℕ × ℕ => (2*q.1+1)*q.2) := by fun_prop
  have hi : Poly internal := Poly.comp poly_take
    (Poly.pair (Poly.comp poly_drop (Poly.pair hc hn)) (Poly.comp hcalc (Poly.pair hn hlen)))
  have hctx : Poly (fun p : CircArgs => (p.1,p.2.2.1,internal p,p.2.2.2.1,nonce p)) :=
    Poly.pair Poly.fst (Poly.pair (by fun_prop) (Poly.pair hi (Poly.pair (by fun_prop) hnonce)))
  have hpay := Poly.comp (poly_tablePayload M hM) (Poly.pair hctx (Poly.comp Poly.fst hp))
  have hmask : Poly (fun p : CircArgs => (plan p).2.map
      (nativeFlip p.1 p.2.2.1 (internal p) p.2.2.2.1)) := by
    have hflip : Poly (fun x : CircArgs × ℕ => (x.1.1,x.1.2.2.1,internal x.1,x.1.2.2.2.1,x.2)) :=
      Poly.pair (by fun_prop) (Poly.pair (by fun_prop)
        (Poly.pair (Poly.comp hi Poly.fst) (Poly.pair (by fun_prop) Poly.snd)))
    exact Poly.list_map (f := fun (p : CircArgs) j => nativeFlip p.1 p.2.2.1 (internal p) p.2.2.2.1 j)
      (Poly.comp poly_nativeFlip hflip) (Poly.comp Poly.snd hp)
  exact Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append (Poly.pair hnonce hpay)) hmask)

theorem nativeRealBits_exact (F : PRFFamily) (nField clock raw : Str) (ell s : ℕ)
    (C : RestrictedDec.Circuit) (coins : Str) (he : ell ≤ clock.length) (hs : s ≤ clock.length) :
    let n := BeyondDS.decNat nField
    let plan := FixedTopology.compile ell s C
    nativeRealBits (prfWord F) nField clock raw ell s C.gates C.outs coins =
      realBits (F n) (coins.take n) (fullKey n ell raw ((coins.drop n).take ((2*n+1)*plan.1.length))) ell s C := by
  let P := FixedTopology.nativePlan clock ell s C.gates C.outs
  let Q := FixedTopology.compile ell s C
  have h := FixedTopology.nativePlan_exact clock ell s C he hs
  have hgs : P.1.map FixedTopology.interpret = Q.1 := congrArg Prod.fst h
  have hos : P.2 = Q.2 := congrArg (@Prod.snd (List FixedTopology.Gate) (List ℕ)) h
  have hlen : P.1.length = Q.1.length := by simpa using congrArg List.length hgs
  unfold nativeRealBits realBits
  dsimp only
  simp only [show FixedTopology.nativePlan clock ell s C.gates C.outs = P from rfl,
    show FixedTopology.compile ell s C = Q from rfl, hlen, tablePayload_exact, hgs, hos]
  simp only [realOutputMasks,List.append_assoc]
  congr 2
  apply List.map_congr_left
  intro j hj
  exact nativeFlip_exact _ _ _ _ j

end PPSLattice.GarbRows


namespace PPSLattice.GarbRows

private def circMachine (M : Str → Str) (p : Str × Str) : Str :=
  let a := BeyondDS.untup p.1
  let n := a.getD 0 []
  let s := a.getD 1 []
  let ell := a.getD 2 []
  let raw := a.getD 3 []
  let c := nativeCircuit (a.getD 4 [])
  nativeRealBits M n (s++ell) raw (BeyondDS.decNat ell) (BeyondDS.decNat s) c.1 c.2 p.2

private theorem poly_circMachine (M : Str → Str) (hM : Poly M) : Poly (circMachine M) := by
  unfold circMachine
  dsimp only
  let f (k : ℕ) (p : Str × Str) := (BeyondDS.untup p.1).getD k []
  have hf (k : ℕ) : Poly (f k) := by unfold f; fun_prop
  have hpair : Poly (fun p : Str × Str => nativeCircuit (f 4 p)) :=
    Poly.comp poly_nativeCircuit (hf 4)
  have harg : Poly (fun p : Str × Str => (f 0 p, f 1 p++f 2 p, f 3 p,
      BeyondDS.decNat (f 2 p),BeyondDS.decNat (f 1 p),
      (nativeCircuit (f 4 p)).1,(nativeCircuit (f 4 p)).2,p.2)) :=
    Poly.pair (hf 0) (Poly.pair (Poly.comp Poly.list_append (Poly.pair (hf 1) (hf 2)))
      (Poly.pair (hf 3) (Poly.pair (Poly.comp BeyondDS.poly_decNat (hf 2))
        (Poly.pair (Poly.comp BeyondDS.poly_decNat (hf 1))
          (Poly.pair (Poly.comp Poly.fst hpair) (Poly.pair (Poly.comp Poly.snd hpair) Poly.snd))))))
  exact Poly.comp (f := fun p : CircArgs =>
    nativeRealBits M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) (poly_nativeRealBits M hM) harg

abbrev CircInput := PublicGarb.Context × RestrictedDec.Circuit

private def circCode (a : CircInput) : Str := PublicGarb.argsCode a.1 [a.2.code]

private def circCoinCount (a : CircInput) : ℕ :=
  a.1.1 + (2*a.1.1+1)*(FixedTopology.compile a.1.2.2.1 a.1.2.1 a.2).1.length

private theorem circMachine_onCode (F : PRFFamily) (n s ell : ℕ) (raw : Str)
    (C : RestrictedDec.Circuit) (coins : Str) :
    circMachine (prfWord F) (circCode ((n,s,ell,raw),C),coins) =
      realBits (F n) (coins.take n)
        (fullKey n ell raw ((coins.drop n).take ((2*n+1)*(FixedTopology.compile ell s C).1.length)))
        ell s C := by
  have he : ell ≤ (encNat s ++ encNat ell).length := by simp [encNat]; omega
  have hs : s ≤ (encNat s ++ encNat ell).length := by simp [encNat]
  have h := nativeRealBits_exact F (encNat n) (encNat s ++ encNat ell) raw ell s C coins he hs
  simp only [BeyondDS.decNat_encNat_checked] at h
  unfold circMachine circCode PublicGarb.argsCode
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,nativeCircuit_code,
    BeyondDS.decNat_encNat_checked]
  refine h.trans ?_
  exact congrArg (fun d => realBits (F d) (coins.take n)
    (fullKey d ell raw ((coins.drop n).take ((2*n+1)*(FixedTopology.compile ell s C).1.length)))
    ell s C) (BeyondDS.decNat_encNat_checked n)

private noncomputable def circReserve : ℕ[X] :=
  X + (2*X+1)*(X*(3*X+2)+(2*X+1)*X)

private theorem circCoinCount_bound (a : CircInput) :
    circCoinCount a ≤ circReserve.eval (circCode a).length := by
  rcases a with ⟨⟨n,s,ell,raw⟩,C⟩
  let w := circCode ((n,s,ell,raw),C)
  let L := w.length
  have hw : L = 2*(n+s+ell+raw.length+C.code.length+8) := by
    simp [L,w,circCode,PublicGarb.argsCode,BeyondDS.tup_length_eq,encNat]
    omega
  have hc : C.outs.length ≤ C.code.length := by
    have hl : C.outs.length ≤ (BeyondDS.tup (C.outs.map encNat)).length := by
      simp only [BeyondDS.tup_length_eq,List.length_map]
      omega
    simp only [RestrictedDec.Circuit.code,BeyondDS.tup_length_eq,List.length_cons,List.length_nil,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hl ⊢
    omega
  have hn : n ≤ L := by omega
  have he : ell ≤ L := by omega
  have hs : s ≤ L := by omega
  have ho : C.outs.length ≤ L := by omega
  have hlim₁ : s*(2*ell+s+2) ≤ L*(3*L+2) := Nat.mul_le_mul hs (by omega)
  have hlim₂ : (ell+s+1)*C.outs.length ≤ (2*L+1)*L := Nat.mul_le_mul (by omega) ho
  have hb := Nat.add_le_add hlim₁ hlim₂
  change n + (2*n+1)*(FixedTopology.compile ell s C).1.length ≤ circReserve.eval L
  rw [FixedTopology.compile_gateCount,FixedTopology.baseGateCount_closedForm]
  simpa [circReserve] using Nat.add_le_add hn (Nat.mul_le_mul (by omega : 2*n+1 ≤ 2*L+1) hb)

theorem publicScheme_circ_runtime (F : PRFFamily) (hF : Poly (prfWord F)) :
    PPTSampler (fun a : CircInput => PublicGarb.argsCode a.1 [a.2.code])
      (fun a => (publicScheme F).circGarb a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  change PPTSampler circCode _
  refine PPTSampler.of_native_prefix circCode circCoinCount _ (circMachine (prfWord F))
    (poly_circMachine (prfWord F) hF) circReserve circCoinCount_bound ?_ ?_
  · rintro ⟨⟨n,s,ell,raw⟩,C⟩ r
    rw [circMachine_onCode,circMachine_onCode]
    let k := (2*n+1)*(FixedTopology.compile ell s C).1.length
    change realBits (F n) ((r.take (n+k)).take n)
        (fullKey n ell raw (((r.take (n+k)).drop n).take k)) ell s C =
      realBits (F n) (r.take n) (fullKey n ell raw ((r.drop n).take k)) ell s C
    simp [List.take_take, List.drop_take]
  · rintro ⟨⟨n,s,ell,raw⟩,C⟩
    change circuitLaw F n s ell raw C = _
    rw [circuitLaw_fromUniformWord]
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp]
    congr 1
    funext q
    symm
    exact circMachine_onCode F n s ell raw C (List.ofFn q)

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

def nativeInputLabels (nField raw x : Str) : List Str :=
  (List.range x.length).map fun i => nativeWire nField raw i (x.getD i false)

@[fun_prop] theorem poly_nativeInputLabels : Poly (fun p : Str × Str × Str =>
    nativeInputLabels p.1 p.2.1 p.2.2) := by
  unfold nativeInputLabels
  exact Poly.list_map (f := fun (p : Str × Str × Str) i =>
      nativeWire p.1 p.2.1 i (p.2.2.getD i false))
    (by fun_prop) (Poly.comp (f := fun w : Str => List.range w.length) Poly.list_indices (by fun_prop))

theorem nativeInputLabels_exact (nField raw x : Str) :
    nativeInputLabels nField raw x =
      (tapeLabels (rawKey (BeyondDS.decNat nField) raw) x).map List.ofFn := by
  unfold nativeInputLabels tapeLabels
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < x.length := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_mapIdx,List.getD_eq_getElem _ _ h]
    exact nativeWire_exact _ _ _ _

theorem nativeMaskWord_exact (nField nonce target : Str) (labels : List Str) (outs : List ℕ)
    (h : target.length = outs.length) :
    nativeOutputs nField labels outs target =
      List.ofFn (xorLabel (readLabel outs.length target)
        (simOutput outs (nonce, labels.map (readLabel (BeyondDS.decNat nField+1))))) := by
  rw [nativeOutputs_exact]
  unfold evalOutputs
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    have hi' : i < target.length := by simp [h] at hi; omega
    simp only [List.getElem_map, List.getElem_zip,List.getElem_ofFn,xorLabel,readLabel,simOutput]
    rw [List.getD_eq_getElem _ _ hi']
    exact Bool.xor_comm _ _

private def simData (M : Str → Str) (nField clock raw : Str) (ell s : ℕ) (x y coins : Str) : Str :=
  let n := BeyondDS.decNat nField
  let top := nativeTopology clock ell s y.length
  let width := 4*(n+1)*top.1.length
  let nonce := coins.take n
  let packed := (coins.drop n).take width
  let initial := nativeInputLabels nField raw x
  let jobs := nativeJobs nField nonce packed top.1
  let tape := jobs.foldl (fun w g => evalStep M (w,g)) initial
  nonce ++ packed ++ nativeOutputs nField tape top.2 y

abbrev SimData := Str × Str × Str × ℕ × ℕ × Str × Str × Str

private theorem poly_simData (M : Str → Str) (hM : Poly M) :
    Poly (fun p : SimData => simData M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold simData
  dsimp only
  let n (p : SimData) := BeyondDS.decNat p.1
  let coin (p : SimData) := p.2.2.2.2.2.2.2
  let top (p : SimData) := nativeTopology p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1.length
  let nonce (p : SimData) := (coin p).take (n p)
  let body (p : SimData) := ((coin p).drop (n p)).take (4*(n p+1)*(top p).1.length)
  let initial (p : SimData) := nativeInputLabels p.1 p.2.2.1 p.2.2.2.2.2.1
  let jobs (p : SimData) := nativeJobs p.1 (nonce p) (body p) (top p).1
  have hn : Poly n := Poly.comp BeyondDS.poly_decNat Poly.fst
  have hc : Poly coin := by unfold coin; fun_prop
  have ht : Poly top := by
    unfold top
    have ha : Poly (fun p : SimData => (p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.2.1.length)) := by fun_prop
    exact Poly.comp poly_nativeTopology ha
  have hnonce : Poly nonce := Poly.comp poly_take (Poly.pair hc hn)
  have hcount : Poly (fun p : SimData => (top p).1.length) := Poly.comp Poly.list_length (Poly.comp Poly.fst ht)
  have hlen : Poly (fun a : ℕ × ℕ => 4*(a.1+1)*a.2) := by fun_prop
  have hbody : Poly body := Poly.comp poly_take
    (Poly.pair (Poly.comp poly_drop (Poly.pair hc hn)) (Poly.comp hlen (Poly.pair hn hcount)))
  have hi : Poly initial := by
    unfold initial
    have harg : Poly (fun p : SimData => (p.1,p.2.2.1,p.2.2.2.2.2.1)) := by fun_prop
    exact Poly.comp poly_nativeInputLabels harg
  have hj : Poly jobs :=
    Poly.comp poly_nativeJobs (Poly.pair Poly.fst (Poly.pair hnonce (Poly.pair hbody (Poly.comp Poly.fst ht))))
  have hf := Poly.comp (poly_evalFold M hM) (Poly.pair hj hi)
  have hy : Poly (fun p : SimData => p.2.2.2.2.2.2.1) := by fun_prop
  have hr := Poly.comp poly_nativeOutputs (Poly.pair Poly.fst (Poly.pair hf (Poly.pair (Poly.comp Poly.snd ht) hy)))
  exact Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append (Poly.pair hnonce hbody)) hr)

private def simMachine (M : Str → Str) (p : Str × Str) : Str :=
  let fs := BeyondDS.untup p.1
  let n := fs.getD 0 []
  let s := fs.getD 1 []
  let ell := fs.getD 2 []
  let raw := fs.getD 3 []
  let x := fs.getD 4 []
  let y := fs.getD 5 []
  simData M n (s++ell++y) raw (BeyondDS.decNat ell) (BeyondDS.decNat s) x y p.2

private theorem poly_simMachine (M : Str → Str) (hM : Poly M) : Poly (simMachine M) := by
  unfold simMachine
  let f (i : ℕ) (p : Str × Str) := (BeyondDS.untup p.1).getD i []
  have hf (i : ℕ) : Poly (f i) := by unfold f; fun_prop
  have hc : Poly (fun p : Str × Str => f 1 p++f 2 p++f 5 p) :=
    Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append (Poly.pair (hf 1) (hf 2))) (hf 5))
  have ha : Poly (fun p : Str × Str => (f 0 p, f 1 p++f 2 p++f 5 p, f 3 p,
      BeyondDS.decNat (f 2 p),BeyondDS.decNat (f 1 p),f 4 p,f 5 p,p.2)) :=
    Poly.pair (hf 0) (Poly.pair hc (Poly.pair (hf 3) (Poly.pair (Poly.comp BeyondDS.poly_decNat (hf 2))
      (Poly.pair (Poly.comp BeyondDS.poly_decNat (hf 1)) (Poly.pair (hf 4) (Poly.pair (hf 5) Poly.snd))))))
  exact Poly.comp (f := fun p : SimData => simData M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) (poly_simData M hM) ha

private theorem simData_correct (F : PRFFamily) (nField clock raw : Str) (ell s : ℕ)
    (x y coins : Str) (hell : ell ≤ clock.length) (hs : s ≤ clock.length) (hy : y.length ≤ clock.length) :
    let n := BeyondDS.decNat nField
    let T := publicTopology ell s y.length
    let width := 4*(n+1)*T.1.length
    let nonce := coins.take n
    let body := (coins.drop n).take width
    let tag := tapeLabels (rawKey n raw) x
    let tape := evalTables (F n) nonce 0 T.1 (readTables (n+1) T.1.length body) tag
    simData (prfWord F) nField clock raw ell s x y coins =
      nonce ++ body ++ List.ofFn (xorLabel (readLabel T.2.length y) (simOutput T.2 (nonce,tape))) := by
  let n := BeyondDS.decNat nField
  let T := publicTopology ell s y.length
  let width := 4*(n+1)*T.1.length
  let nonce := coins.take n
  let body := (coins.drop n).take width
  let input := nativeInputLabels nField raw x
  let tape := (nativeJobs nField nonce body T.1).foldl (fun w g => evalStep (prfWord F) (w,g)) input
  have hyl : y.length = T.2.length := (publicTopology_outs _ _ _).symm
  unfold simData
  dsimp only
  rw [nativeTopology_exact _ _ _ _ hell hs hy]
  change nonce ++ body ++ nativeOutputs nField tape T.2 y = _
  rw [nativeMaskWord_exact nField nonce y tape T.2 hyl]
  have ht : tape.map (readLabel (n+1)) =
      evalTables (F n) nonce 0 T.1 (readTables (n+1) T.1.length body) (input.map (readLabel (n+1))) :=
    nativeTableEval_exact F nField nonce body T.1 input
  rw [ht]
  have htape : input.map (readLabel (n+1)) = tapeLabels (rawKey n raw) x := by
    unfold input
    rw [nativeInputLabels_exact,List.map_map]
    have h : readLabel (n+1) ∘ List.ofFn = (id : Label (n+1) → Label (n+1)) := by
      funext a
      simpa using readLabel_ofFn_append a []
    rw [h,List.map_id]
  rw [htape]

end PPSLattice.GarbRows


namespace PPSLattice.GarbRows

abbrev SimInput := PublicGarb.Context × Str × Str

private def simCode (a : SimInput) : Str := PublicGarb.argsCode a.1 [a.2.1,a.2.2]

private def simCoinCount (a : SimInput) : ℕ :=
  a.1.1+4*(a.1.1+1)*(publicTopology a.1.2.2.1 a.1.2.1 a.2.2.length).1.length

private def simEmission (F : PRFFamily) (n s ell : ℕ) (raw x y coins : Str) : Str :=
  let T := publicTopology ell s y.length
  let width := 4*(n+1)*T.1.length
  let nonce := coins.take n
  let body := (coins.drop n).take width
  let tag := tapeLabels (rawKey n raw) x
  let tape := evalTables (F n) nonce 0 T.1 (readTables (n+1) T.1.length body) tag
  nonce ++ body ++ List.ofFn (xorLabel (readLabel T.2.length y) (simOutput T.2 (nonce,tape)))

private theorem simMachine_onCode (F : PRFFamily) (n s ell : ℕ) (raw x y coins : Str) :
    simMachine (prfWord F) (simCode ((n,s,ell,raw),x,y),coins) =
      simEmission F n s ell raw x y coins := by
  have he : ell ≤ (encNat s ++ encNat ell ++ y).length := by simp [encNat] <;> omega
  have hs : s ≤ (encNat s ++ encNat ell ++ y).length := by simp [encNat] <;> omega
  have hy : y.length ≤ (encNat s ++ encNat ell ++ y).length := by simp <;> omega
  have h := simData_correct F (encNat n) (encNat s ++ encNat ell ++ y) raw ell s x y coins he hs hy
  unfold simCode PublicGarb.argsCode simMachine
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
    BeyondDS.decNat_encNat_checked]
  exact h.trans (congrArg (fun d => simEmission F d s ell raw x y coins)
    (BeyondDS.decNat_encNat_checked n))

private noncomputable def simReserve : ℕ[X] :=
  X + 4*(X+1)*(X*(3*X+2)+(2*X+1)*X)

private theorem simCoinCount_bound (a : SimInput) :
    simCoinCount a ≤ simReserve.eval (simCode a).length := by
  rcases a with ⟨⟨n,s,ell,raw⟩,x,y⟩
  let w := simCode ((n,s,ell,raw),x,y)
  let L := w.length
  have hw : L = 2*(n+s+ell+raw.length+x.length+y.length+9) := by
    simp [L,w,simCode,PublicGarb.argsCode,BeyondDS.tup_length_eq,encNat]
    omega
  have hn : n ≤ L := by omega
  have hs : s ≤ L := by omega
  have hm : y.length ≤ L := by omega
  have hbase : s*(2*ell+s+2) ≤ L*(3*L+2) := Nat.mul_le_mul hs (by omega)
  have hout : (ell+s+1)*y.length ≤ (2*L+1)*L := Nat.mul_le_mul (by omega) hm
  change n+4*(n+1)*(publicTopology ell s y.length).1.length ≤ simReserve.eval L
  rw [publicTopology_size,FixedTopology.baseGateCount_closedForm]
  simpa [simReserve] using Nat.add_le_add hn
    (Nat.mul_le_mul (by omega : 4*(n+1) ≤ 4*(L+1)) (Nat.add_le_add hbase hout))

/-- Exact simulator runtime, using the same native evaluation fold on random tables. -/
theorem publicScheme_sim_runtime (F : PRFFamily) (hF : Poly (prfWord F)) :
    PPTSampler (fun a : SimInput => PublicGarb.argsCode a.1 [a.2.1,a.2.2])
      (fun a => (publicScheme F).sim a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2) := by
  change PPTSampler simCode _
  refine PPTSampler.of_native_prefix simCode simCoinCount _ (simMachine (prfWord F))
    (poly_simMachine (prfWord F) hF) simReserve simCoinCount_bound ?_ ?_
  · rintro ⟨⟨n,s,ell,raw⟩,x,y⟩ r
    rw [simMachine_onCode,simMachine_onCode]
    let width := 4*(n+1)*(publicTopology ell s y.length).1.length
    change simEmission F n s ell raw x y (r.take (n+width)) = _
    simp [simEmission, width, List.take_take, List.drop_take]
  · rintro ⟨⟨n,s,ell,raw⟩,x,y⟩
    change simulatorLaw F n s ell raw x y = _
    unfold simulatorLaw
    rw [simBits_fromWord]
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp]
    congr 1
    funext q
    symm
    exact simMachine_onCode F n s ell raw x y (List.ofFn q)

end PPSLattice.GarbRows

theorem solution (F : GarbRows.PRFFamily)
    (hF : Poly (fun w : Str =>
      let fs := BeyondDS.untup w
      let n := BeyondDS.decNat (fs.getD 0 [])
      List.ofFn (F n (GarbRows.readLabel n (fs.getD 1 [])) (fs.getD 2 [])))) :
    (GarbRows.publicScheme F).Efficient := by
  have hm : Poly (GarbRows.prfWord F) := hF
  exact ⟨GarbRows.publicScheme_setup_runtime F,GarbRows.publicScheme_inpGarb_runtime F,
    GarbRows.publicScheme_circ_runtime F hm,GarbRows.publicScheme_eval_runtime F hm,
    GarbRows.publicScheme_sim_runtime F hm⟩
