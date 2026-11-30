-- Prove2me | Definitions.hex_36.hex_20.Def_ALMC_044
-- name    : ALMC_044
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:25.839114+00:00
-- url     : https://prove2.me/theorems/36203919-8ef1-59e1-9c4c-5e561b004881
-- title:
--   Almost-linear modular composition library, part 044
-- statement:
--   Part `ALMC_044` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.PF.PolyAL2FT`, `Solutions.PF.PolyAL2Tw`, `Solutions.PF.PolyAL2`, `Solutions.PF.PolyALIface`, `Solutions.PF.PolyAL3` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_033`, `Definitions.Def_ALMC_036`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1a.hex_84.Def_ALMC_033
import Definitions.hex_f1.hex_be.Def_ALMC_036

section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
abbrev TSt := List RingGate × List Wire × List Wire
abbrev encTSt : TSt ↪ List Bool := encPair (encList encGate) (encPair (encList encWire) (encList encWire))
def setL (l : List Wire) (j : ℕ) (v : Wire) : List Wire :=
  (List.range l.length).map fun i => if i = j then v else l.getD i FT.z0
theorem setL_eq (l : List Wire) (j : ℕ) (v : Wire) : setL l j v = l.set j v := by
  apply List.ext_getElem
  · simp [setL]
  · intro i h1 h2
    have hi : i < l.length := by simpa [setL] using h1
    simp only [setL, List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), List.getD_eq_getElem _ _ hi]
theorem setL_length (l : List Wire) (j : ℕ) (v : Wire) : (setL l j v).length = l.length := by
  simp [setL]
def toT (s : FT.St) : TSt := (s.gs, s.ag, s.ax)
def emitT (s : TSt) (g : RingGate) : TSt := (s.1 ++ [g], s.2)
theorem emitT_toT (s : FT.St) (g : RingGate) : emitT (toT s) g = toT (s.emit g) := rfl
def contribT (p : ℕ) (w c : Wire) (s : TSt) : TSt :=
  w.elim
    (fun j => if p ≤ j then (s.1 ++ [RingGate.add (s.2.2.getD (j - p) FT.z0) c], s.2.1,
        setL s.2.2 (j - p) (.gate s.1.length)) else s)
    (fun _ => s)
    (fun j => (s.1 ++ [RingGate.add (s.2.1.getD j FT.z0) c], setL s.2.1 j (.gate s.1.length), s.2.2))
theorem contribT_eq (p : ℕ) (w c : Wire) (s : FT.St) :
    contribT p w c (toT s) = toT (FT.contrib p w c s) := by
  cases w with
  | input j =>
    by_cases h : p ≤ j
    · simp only [contribT, Wire.elim, FT.contrib, toT]
      rw [if_pos h, if_pos h, setL_eq]
    · simp only [contribT, Wire.elim, FT.contrib, toT]
      rw [if_neg h, if_neg h]
  | integer z => rfl
  | gate j =>
    simp only [contribT, Wire.elim, FT.contrib, toT]
    rw [setL_eq]
def primE (p : ℕ) (w : Wire) : Wire :=
  w.elim (fun j => if j < p then .input j else FT.z0) (fun z => .integer z) (fun k => .gate k)
theorem primE_eq (p : ℕ) (w : Wire) : primE p w = FT.prim p w := by
  cases w <;> simp [primE, Wire.elim, FT.prim, Wire.subst, FT.sig0]
def gstepT (p i : ℕ) (g : RingGate) (s : TSt) : TSt :=
  g.elim
    (fun u v => contribT p v (s.2.1.getD i FT.z0) (contribT p u (s.2.1.getD i FT.z0) s))
    (fun u v => contribT p v (.gate s.1.length)
        (contribT p u (s.2.1.getD i FT.z0) (emitT s (.sub FT.z0 (s.2.1.getD i FT.z0)))))
    (fun u v => contribT p v (.gate (s.1.length + 1))
        (contribT p u (.gate s.1.length)
          (emitT (emitT s (.mul (s.2.1.getD i FT.z0) (primE p v))) (.mul (s.2.1.getD i FT.z0) (primE p u)))))
theorem gstepT_eq (p i : ℕ) (g : RingGate) (s : FT.St) :
    gstepT p i g (toT s) = toT (FT.gstep p i g s) := by
  cases g with
  | add u v =>
    simp only [gstepT, RingGate.elim, contribT_eq]; rfl
  | sub u v =>
    simp only [gstepT, RingGate.elim, emitT_toT, contribT_eq]; rfl
  | mul u v =>
    simp only [gstepT, RingGate.elim, emitT_toT, contribT_eq, primE_eq]; rfl
theorem outPhase_eq (p : ℕ) (outs : List Wire) (k : ℕ) (s : FT.St) :
    toT (FT.outPhase p outs k s) =
      (List.range k).foldl (fun t i => contribT p (outs.getD i FT.z0) (.input (p + i)) t) (toT s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, contribT_eq]
    rfl
theorem gatePhase_eq (p : ℕ) (gs : List RingGate) (k : ℕ) (s : FT.St) :
    toT (FT.gatePhase p gs k s) =
      (List.range k).reverse.foldl (fun t i => gstepT p i (gs.getD i FT.dfltGate) t) (toT s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, gstepT_eq, ← ih]
    rfl
theorem range_reverse_eq (k : ℕ) :
    (List.range k).reverse = (List.range k).map (fun i => k - 1 - i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]
def prepG (p : ℕ) (g : RingGate) : RingGate :=
  g.elim (fun a b => .add (primE p a) (primE p b)) (fun a b => .sub (primE p a) (primE p b))
    (fun a b => .mul (primE p a) (primE p b))
theorem prepG_eq (p : ℕ) (g : RingGate) : prepG p g = RingGate.subst (FT.sig0 p) 0 g := by
  cases g <;> simp only [prepG, RingGate.elim, RingGate.subst, primE_eq] <;> rfl
abbrev FX := Circuit × ℕ × ℕ
abbrev encFX : FX ↪ List Bool := encPair encCirc (encPair encUnary encUnary)
def tStartT (x : FX) : TSt :=
  (x.1.gates.map (prepG x.2.1), List.replicate x.1.gates.length FT.z0, List.replicate x.2.2 FT.z0)
def outStepT (P : Circuit × ℕ) (s : TSt) (k : ℕ) : TSt :=
  contribT P.2 (P.1.outputs.getD k FT.z0) (.input (P.2 + k)) s
def outFold (x : FX) : TSt :=
  (List.range x.1.outputs.length).foldl (outStepT (x.1, x.2.1)) (tStartT x)
def gateStepT (P : Circuit × ℕ) (s : TSt) (i : ℕ) : TSt :=
  gstepT P.2 i (P.1.gates.getD i FT.dfltGate) s
def gateFold (x : FX) : TSt :=
  ((List.range x.1.gates.length).map (fun i => x.1.gates.length - 1 - i)).foldl
    (gateStepT (x.1, x.2.1)) (outFold x)
theorem tFinal_eq (F : Circuit) (p n : ℕ) : toT (FT.tFinal F p n) = gateFold (F, p, n) := by
  unfold FT.tFinal gateFold outFold
  rw [gatePhase_eq, outPhase_eq, range_reverse_eq]
  have e : toT (FT.tStart F p n) = tStartT (F, p, n) := by
    simp only [toT, FT.tStart, tStartT, FT.prep]
    congr 1
  rw [e]
  rfl
theorem flatT_eq (F : Circuit) (p n : ℕ) :
    FT.flatT F p n = ⟨(gateFold (F, p, n)).1, (gateFold (F, p, n)).2.2⟩ := by
  rw [← tFinal_eq]; rfl
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem subU_pt {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x - b x) encIn encUnary :=
  ComputableTidilyInPolyTime.unary_sub.comp (ha.prod hb)
theorem addU_pt {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x + b x) encIn encUnary :=
  ComputableTidilyInPolyTime.unary_add.comp (ha.prod hb)
theorem setL_pt' {l : γ → List Wire} {j : γ → ℕ} {v : γ → Wire}
    (hl : ComputableTidilyInPolyTime l encIn (encList encWire))
    (hj : ComputableTidilyInPolyTime j encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encWire) :
    ComputableTidilyInPolyTime (fun x => setL (l x) (j x) (v x)) encIn (encList encWire) := by
  unfold setL
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hl)) ?_
  have hl' : ComputableTidilyInPolyTime (fun p : γ × ℕ => l p.1) (encPair encIn encUnary)
      (encList encWire) := hl.comp (ComputableTidilyInPolyTime.fst encIn encUnary)
  have hj' : ComputableTidilyInPolyTime (fun p : γ × ℕ => j p.1) (encPair encIn encUnary) encUnary :=
    hj.comp (ComputableTidilyInPolyTime.fst encIn encUnary)
  have hv' : ComputableTidilyInPolyTime (fun p : γ × ℕ => v p.1) (encPair encIn encUnary) encWire :=
    hv.comp (ComputableTidilyInPolyTime.fst encIn encUnary)
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (ComputableTidilyInPolyTime.snd _ _) hj') hv'
    (listGetD_pt' FT.z0 hl' (ComputableTidilyInPolyTime.snd _ _))
theorem emitT_pt' {s : γ → TSt} {g : γ → RingGate} (hs : ComputableTidilyInPolyTime s encIn encTSt)
    (hg : ComputableTidilyInPolyTime g encIn encGate) :
    ComputableTidilyInPolyTime (fun x => emitT (s x) (g x)) encIn encTSt :=
  (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.fst' hs) (sing' hg)).prod
    (ComputableTidilyInPolyTime.snd' hs)
theorem primE_pt' {p : γ → ℕ} {w : γ → Wire} (hp : ComputableTidilyInPolyTime p encIn encUnary)
    (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => primE (p x) (w x)) encIn encWire := by
  unfold primE
  refine Wire.elim_pt hw ?_ ?_ ?_
  · have hp' : ComputableTidilyInPolyTime (fun q : γ × ℕ => p q.1) (encPair encIn encUnary) encUnary :=
      hp.comp (ComputableTidilyInPolyTime.fst encIn encUnary)
    exact ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hp')
      (Wire.input_pt' (ComputableTidilyInPolyTime.snd _ _)) (ComputableTidilyInPolyTime.const _)
  · exact Wire.integer_pt' (ComputableTidilyInPolyTime.snd _ _)
  · exact Wire.gate_pt' (ComputableTidilyInPolyTime.snd _ _)
theorem prepG_pt' {p : γ → ℕ} {g : γ → RingGate} (hp : ComputableTidilyInPolyTime p encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encGate) :
    ComputableTidilyInPolyTime (fun x => prepG (p x) (g x)) encIn encGate := by
  unfold prepG
  refine RingGate.elim_pt hg ?_ ?_ ?_
  all_goals
    have hp' : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => p q.1)
        (encPair encIn (encPair encWire encWire)) encUnary :=
      hp.comp (ComputableTidilyInPolyTime.fst _ _)
    have ha : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => q.2.1)
        (encPair encIn (encPair encWire encWire)) encWire :=
      ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd _ _)
    have hb : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => q.2.2)
        (encPair encIn (encPair encWire encWire)) encWire :=
      ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd _ _)
  · exact RingGate.add_pt' (primE_pt' hp' ha) (primE_pt' hp' hb)
  · exact RingGate.sub_pt' (primE_pt' hp' ha) (primE_pt' hp' hb)
  · exact RingGate.mul_pt' (primE_pt' hp' ha) (primE_pt' hp' hb)
end
abbrev CIn := ℕ × Wire × Wire × TSt
abbrev encCIn : CIn ↪ List Bool := encPair encUnary (encPair encWire (encPair encWire encTSt))
theorem contribT_pt :
    ComputableTidilyInPolyTime (fun r : CIn => contribT r.1 r.2.1 r.2.2.1 r.2.2.2) encCIn encTSt := by
  unfold contribT
  refine Wire.elim_pt (by fun_prop) ?_ ?_ ?_
  · have hp : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.1.1) (encPair encCIn encUnary) encUnary := by
      fun_prop
    have hj : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.2) (encPair encCIn encUnary) encUnary :=
      ComputableTidilyInPolyTime.snd _ _
    have hc : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.1.2.2.1) (encPair encCIn encUnary) encWire := by
      fun_prop
    have hs : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.1.2.2.2) (encPair encCIn encUnary) encTSt := by
      fun_prop
    have hg := ComputableTidilyInPolyTime.fst' hs
    have ha := ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' hs)
    have hx := ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' hs)
    have hjp := subU_pt hj hp
    refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_le' hp hj) ?_ hs
    exact (ComputableTidilyInPolyTime.listAppend' hg
      (sing' (RingGate.add_pt' (listGetD_pt' FT.z0 hx hjp) hc))).prod
      (ha.prod (setL_pt' hx hjp (Wire.gate_pt' (length_pt' hg))))
  · have hs : ComputableTidilyInPolyTime (fun q : CIn × ℤ => q.1.2.2.2) (encPair encCIn encIntBin) encTSt := by
      fun_prop
    exact hs
  · have hj : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.2) (encPair encCIn encUnary) encUnary :=
      ComputableTidilyInPolyTime.snd _ _
    have hc : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.1.2.2.1) (encPair encCIn encUnary) encWire := by
      fun_prop
    have hs : ComputableTidilyInPolyTime (fun q : CIn × ℕ => q.1.2.2.2) (encPair encCIn encUnary) encTSt := by
      fun_prop
    have hg := ComputableTidilyInPolyTime.fst' hs
    have ha := ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' hs)
    have hx := ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' hs)
    exact (ComputableTidilyInPolyTime.listAppend' hg
      (sing' (RingGate.add_pt' (listGetD_pt' FT.z0 ha hj) hc))).prod
      ((setL_pt' ha hj (Wire.gate_pt' (length_pt' hg))).prod hx)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem contribT_pt' {p : γ → ℕ} {w c : γ → Wire} {s : γ → TSt}
    (hp : ComputableTidilyInPolyTime p encIn encUnary) (hw : ComputableTidilyInPolyTime w encIn encWire)
    (hc : ComputableTidilyInPolyTime c encIn encWire) (hs : ComputableTidilyInPolyTime s encIn encTSt) :
    ComputableTidilyInPolyTime (fun x => contribT (p x) (w x) (c x) (s x)) encIn encTSt := by
  have h := contribT_pt.comp (hp.prod (hw.prod (hc.prod hs)))
  exact h
end
abbrev GIn := ℕ × ℕ × RingGate × TSt
abbrev encGIn : GIn ↪ List Bool := encPair encUnary (encPair encUnary (encPair encGate encTSt))
theorem gstepT_pt :
    ComputableTidilyInPolyTime (fun r : GIn => gstepT r.1 r.2.1 r.2.2.1 r.2.2.2) encGIn encTSt := by
  unfold gstepT
  refine RingGate.elim_pt (by fun_prop) ?_ ?_ ?_
  all_goals
    have hp : ComputableTidilyInPolyTime (fun q : GIn × (Wire × Wire) => q.1.1)
        (encPair encGIn (encPair encWire encWire)) encUnary := by fun_prop
    have hi : ComputableTidilyInPolyTime (fun q : GIn × (Wire × Wire) => q.1.2.1)
        (encPair encGIn (encPair encWire encWire)) encUnary := by fun_prop
    have hs : ComputableTidilyInPolyTime (fun q : GIn × (Wire × Wire) => q.1.2.2.2)
        (encPair encGIn (encPair encWire encWire)) encTSt := by fun_prop
    have hu : ComputableTidilyInPolyTime (fun q : GIn × (Wire × Wire) => q.2.1)
        (encPair encGIn (encPair encWire encWire)) encWire := by fun_prop
    have hv : ComputableTidilyInPolyTime (fun q : GIn × (Wire × Wire) => q.2.2)
        (encPair encGIn (encPair encWire encWire)) encWire := by fun_prop
    have hA := listGetD_pt' FT.z0 (ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' hs)) hi
    have hL := length_pt' (ComputableTidilyInPolyTime.fst' hs)
  · exact contribT_pt' hp hv hA (contribT_pt' hp hu hA hs)
  · exact contribT_pt' hp hv (Wire.gate_pt' hL) (contribT_pt' hp hu hA
      (emitT_pt' hs (RingGate.sub_pt' (ComputableTidilyInPolyTime.const _) hA)))
  · have h1 := emitT_pt' (emitT_pt' hs (RingGate.mul_pt' hA (primE_pt' hp hv)))
      (RingGate.mul_pt' hA (primE_pt' hp hu))
    exact contribT_pt' hp hv (Wire.gate_pt' (addU_pt hL (ComputableTidilyInPolyTime.const 1)))
      (contribT_pt' hp hu (Wire.gate_pt' hL) h1)
theorem gstepT_pt' {γ : Type} {encIn : γ ↪ List Bool} {p i : γ → ℕ} {g : γ → RingGate} {s : γ → TSt}
    (hp : ComputableTidilyInPolyTime p encIn encUnary) (hi : ComputableTidilyInPolyTime i encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encGate) (hs : ComputableTidilyInPolyTime s encIn encTSt) :
    ComputableTidilyInPolyTime (fun x => gstepT (p x) (i x) (g x) (s x)) encIn encTSt := by
  have h := gstepT_pt.comp (hp.prod (hi.prod (hg.prod hs)))
  exact h
theorem tStartT_pt : ComputableTidilyInPolyTime tStartT encFX encTSt := by
  have e : tStartT = fun x : FX => ((x.1.gates.map (prepG x.2.1),
      List.replicate x.1.gates.length FT.z0, List.replicate x.2.2 FT.z0) : TSt) := rfl
  rw [e]
  have hF : ComputableTidilyInPolyTime (fun x : FX => x.1) encFX encCirc := ComputableTidilyInPolyTime.fst _ _
  have hp : ComputableTidilyInPolyTime (fun x : FX => x.2.1) encFX encUnary := by fun_prop
  have hn : ComputableTidilyInPolyTime (fun x : FX => x.2.2) encFX encUnary := by fun_prop
  have hG := Circuit.gates_pt' hF
  have hmap : ComputableTidilyInPolyTime (fun x : FX => x.1.gates.map (prepG x.2.1)) encFX (encList encGate) := by
    refine ComputableTidilyInPolyTime.mapWithInput hG ?_
    exact prepG_pt' (hp.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _)
  exact hmap.prod ((ComputableTidilyInPolyTime.replicate (length_pt' hG) (ComputableTidilyInPolyTime.const _)).prod
    (ComputableTidilyInPolyTime.replicate hn (ComputableTidilyInPolyTime.const _)))
abbrev encPS : Circuit × ℕ ↪ List Bool := encPair encCirc encUnary
theorem outStepT_pt : ComputableTidilyInPolyTime
    (fun q : ((Circuit × ℕ) × TSt) × ℕ => outStepT q.1.1 q.1.2 q.2)
    (encPair (encPair encPS encTSt) encUnary) encTSt := by
  unfold outStepT
  have hF : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.1.1)
      (encPair (encPair encPS encTSt) encUnary) encCirc := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.1.2)
      (encPair (encPair encPS encTSt) encUnary) encUnary := by fun_prop
  have hs : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.2)
      (encPair (encPair encPS encTSt) encUnary) encTSt := by fun_prop
  have hk : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.2)
      (encPair (encPair encPS encTSt) encUnary) encUnary := ComputableTidilyInPolyTime.snd _ _
  exact contribT_pt' hp (listGetD_pt' FT.z0 (Circuit.outputs_pt' hF) hk) (Wire.input_pt' (addU_pt hp hk)) hs
theorem gateStepT_pt : ComputableTidilyInPolyTime
    (fun q : ((Circuit × ℕ) × TSt) × ℕ => gateStepT q.1.1 q.1.2 q.2)
    (encPair (encPair encPS encTSt) encUnary) encTSt := by
  unfold gateStepT
  have hF : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.1.1)
      (encPair (encPair encPS encTSt) encUnary) encCirc := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.1.2)
      (encPair (encPair encPS encTSt) encUnary) encUnary := by fun_prop
  have hs : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.1.2)
      (encPair (encPair encPS encTSt) encUnary) encTSt := by fun_prop
  have hk : ComputableTidilyInPolyTime (fun q : ((Circuit × ℕ) × TSt) × ℕ => q.2)
      (encPair (encPair encPS encTSt) encUnary) encUnary := ComputableTidilyInPolyTime.snd _ _
  exact gstepT_pt' hp hk (listGetD_pt' FT.dfltGate (Circuit.gates_pt' hF) hk) hs
def GWF (E : ℕ) (w : Wire) : Prop := WB (2 * E) (8 * E) w
theorem GWF_z0 (E : ℕ) : GWF E FT.z0 := by simp [GWF, WB, FT.z0]
theorem GWF_getD (E : ℕ) {l : List Wire} (h : ∀ v ∈ l, GWF E v) (j : ℕ) : GWF E (l.getD j FT.z0) := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact GWF_z0 E
theorem GWF_gate {E k : ℕ} (hk : k ≤ 8 * E) : GWF E (.gate k) := by
  simp only [GWF, WB]; omega
theorem GWF_input {E i : ℕ} (hi : i ≤ 2 * E) : GWF E (.input i) := by
  simp only [GWF, WB]; omega
theorem GWF_primE {E p : ℕ} {w : Wire} (hw : (encWire w).length ≤ E) : GWF E (primE p w) := by
  have hb := wire_bounds hw
  cases w with
  | input j =>
    simp only [wcode] at hb
    simp only [primE, Wire.elim]
    split_ifs
    · exact GWF_input (by omega)
    · exact GWF_z0 E
  | integer z =>
    simp only [wcode] at hb
    simp only [primE, Wire.elim, GWF, WB]; omega
  | gate k =>
    simp only [wcode] at hb
    simp only [primE, Wire.elim]
    exact GWF_gate (by omega)
theorem GWF_setL {E : ℕ} {l : List Wire} (h : ∀ v ∈ l, GWF E v) {j : ℕ} {v : Wire} (hv : GWF E v) :
    ∀ w ∈ setL l j v, GWF E w := by
  rw [setL_eq]
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with h' | h'
  · exact h w h'
  · subst h'; exact hv
structure TInv (E c : ℕ) (s : TSt) : Prop where
  len : s.1.length ≤ c
  gs : ∀ g ∈ s.1, ∀ w ∈ gW g, GWF E w
  ag : ∀ w ∈ s.2.1, GWF E w
  agl : s.2.1.length ≤ E
  ax : ∀ w ∈ s.2.2, GWF E w
  axl : s.2.2.length ≤ E
theorem TInv.mono {E c c' : ℕ} {s : TSt} (h : TInv E c s) (hc : c ≤ c') : TInv E c' s :=
  ⟨h.len.trans hc, h.gs, h.ag, h.agl, h.ax, h.axl⟩
theorem TInv.push {E c : ℕ} {s : TSt} (h : TInv E c s) {a b : Wire} (ha : GWF E a) (hb : GWF E b)
    (op : Wire → Wire → RingGate) (hop : gW (op a b) = [a, b]) {ag ax : List Wire}
    (hag : ∀ w ∈ ag, GWF E w) (hagl : ag.length ≤ E) (hax : ∀ w ∈ ax, GWF E w) (haxl : ax.length ≤ E) :
    TInv E (c + 1) (s.1 ++ [op a b], ag, ax) := by
  refine ⟨?_, ?_, hag, hagl, hax, haxl⟩
  · have := h.len
    simp only [List.length_append, List.length_singleton]; omega
  · intro g hg w hw
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h.gs g hg w hw
    · rw [hop] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb
theorem TInv.contrib {E c : ℕ} {s : TSt} (h : TInv E c s) (p : ℕ) (w : Wire) {cw : Wire}
    (hcw : GWF E cw) (hc : c ≤ 8 * E) : TInv E (c + 1) (contribT p w cw s) := by
  have hL : GWF E (.gate s.1.length) := GWF_gate (h.len.trans hc)
  cases w with
  | input j =>
    by_cases hp : p ≤ j
    · simp only [contribT, Wire.elim]
      rw [if_pos hp]
      exact h.push (GWF_getD E h.ax _) hcw RingGate.add rfl h.ag h.agl (GWF_setL h.ax hL)
        (by rw [setL_length]; exact h.axl)
    · simp only [contribT, Wire.elim]
      rw [if_neg hp]
      exact h.mono (by omega)
  | integer z => exact h.mono (by omega)
  | gate j =>
    simp only [contribT, Wire.elim]
    exact h.push (GWF_getD E h.ag _) hcw RingGate.add rfl (GWF_setL h.ag hL)
      (by rw [setL_length]; exact h.agl) h.ax h.axl
theorem TInv.gstep {E c : ℕ} {s : TSt} (h : TInv E c s) (p i : ℕ) (g : RingGate)
    (hg : ∀ w ∈ gW g, (encWire w).length ≤ E) (hc : c + 4 ≤ 8 * E) :
    TInv E (c + 4) (gstepT p i g s) := by
  have hA : GWF E (s.2.1.getD i FT.z0) := GWF_getD E h.ag i
  have hl := h.len
  have hL : GWF E (.gate s.1.length) := GWF_gate (by omega)
  cases g with
  | add u v =>
    have h1 := h.contrib p u hA (by omega)
    have h2 := h1.contrib p v hA (by omega)
    exact h2.mono (by omega)
  | sub u v =>
    have h0 : TInv E (c + 1) (emitT s (.sub FT.z0 (s.2.1.getD i FT.z0))) :=
      h.push (GWF_z0 E) hA RingGate.sub rfl h.ag h.agl h.ax h.axl
    have h1 := h0.contrib p u hA (by omega)
    have h2 := h1.contrib p v hL (by omega)
    exact h2.mono (by omega)
  | mul u v =>
    have hu : GWF E (primE p u) := GWF_primE (hg u (by simp [gW, RingGate.elim]))
    have hv : GWF E (primE p v) := GWF_primE (hg v (by simp [gW, RingGate.elim]))
    have h0 : TInv E (c + 1) (emitT s (.mul (s.2.1.getD i FT.z0) (primE p v))) :=
      h.push hA hv RingGate.mul rfl h.ag h.agl h.ax h.axl
    have h0' : TInv E (c + 1 + 1) (emitT (emitT s (.mul (s.2.1.getD i FT.z0) (primE p v)))
        (.mul (s.2.1.getD i FT.z0) (primE p u))) :=
      h0.push hA hu RingGate.mul rfl h0.ag h0.agl h0.ax h0.axl
    have hL1 : GWF E (.gate (s.1.length + 1)) := GWF_gate (by omega)
    have h1 := h0'.contrib p u hL (by omega)
    have h2 := h1.contrib p v hL1 (by omega)
    exact h2.mono (by omega)
theorem len_TSt_le {E c : ℕ} {s : TSt} (h : TInv E c s) (hc : c ≤ 6 * E) :
    (encTSt s).length ≤ 3000 * (E + 1) ^ 2 := by
  have hw : ∀ w, GWF E w → (encWire w).length ≤ 20 * E + 11 := by
    intro w hw; have := len_wire_WB hw; omega
  have hG : ∀ g ∈ s.1, (encGate g).length ≤ 60 * E + 43 := by
    intro g hg
    rw [len_encGate]
    have hm := h.gs g hg
    cases g with
    | add a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; omega
    | sub a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; omega
    | mul a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; omega
  have hA := len_encList_le_mul encGate s.1 _ hG
  have hB := len_encList_le_mul encWire s.2.1 _ (fun w hw' => hw w (h.ag w hw'))
  have hC := len_encList_le_mul encWire s.2.2 _ (fun w hw' => hw w (h.ax w hw'))
  have e : (encTSt s).length = 2 * (encList encGate s.1).length + 1 +
      (2 * (encList encWire s.2.1).length + 1 + (encList encWire s.2.2).length) := by
    simp only [encPair_apply, List.length_append, length_frame]
  rw [e]
  have h1 : s.1.length * (2 * (60 * E + 43) + 1) ≤ (6 * E) * (120 * E + 87) :=
    Nat.mul_le_mul (h.len.trans hc) (by omega)
  have h2 : s.2.1.length * (2 * (20 * E + 11) + 1) ≤ E * (40 * E + 23) := Nat.mul_le_mul h.agl (by omega)
  have h3 : s.2.2.length * (2 * (20 * E + 11) + 1) ≤ E * (40 * E + 23) := Nat.mul_le_mul h.axl (by omega)
  nlinarith
theorem fx_bounds (x : FX) : (encCirc x.1).length ≤ (encFX x).length ∧ x.2.1 ≤ (encFX x).length ∧
    x.2.2 ≤ (encFX x).length := by
  have e : (encFX x).length = 2 * (encCirc x.1).length + 1 + (2 * x.2.1 + 1 + x.2.2) := by
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega
theorem tStart_inv (x : FX) : TInv (encFX x).length x.1.gates.length (tStartT x) := by
  obtain ⟨hF, hp, hn⟩ := fx_bounds x
  refine ⟨by simp [tStartT], ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg w hw
    simp only [tStartT, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have hb : ∀ w ∈ gW g0, (encWire w).length ≤ (encFX x).length :=
      fun w hw => (len_wire_le_circ (gW_mem_allW hg0 hw)).trans hF
    cases g0 with
    | add a b =>
      simp only [prepG, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact GWF_primE (hb a (by simp [gW, RingGate.elim]))
      · exact GWF_primE (hb b (by simp [gW, RingGate.elim]))
    | sub a b =>
      simp only [prepG, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact GWF_primE (hb a (by simp [gW, RingGate.elim]))
      · exact GWF_primE (hb b (by simp [gW, RingGate.elim]))
    | mul a b =>
      simp only [prepG, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact GWF_primE (hb a (by simp [gW, RingGate.elim]))
      · exact GWF_primE (hb b (by simp [gW, RingGate.elim]))
  · intro w hw
    simp only [tStartT, List.mem_replicate] at hw
    rw [hw.2]; exact GWF_z0 _
  · simp only [tStartT, List.length_replicate]; exact (gates_length_le _).trans hF
  · intro w hw
    simp only [tStartT, List.mem_replicate] at hw
    rw [hw.2]; exact GWF_z0 _
  · simp only [tStartT, List.length_replicate]; exact hn
theorem outFold_spec : ComputableTidilyInPolyTime outFold encFX encTSt ∧
    ∀ x, TInv (encFX x).length (x.1.gates.length + x.1.outputs.length) (outFold x) := by
  have hpar : ComputableTidilyInPolyTime (fun x : FX => (x.1, x.2.1)) encFX encPS := by fun_prop
  have hlist : ComputableTidilyInPolyTime (fun x : FX => List.range x.1.outputs.length) encFX
      (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp
      (length_pt' (Circuit.outputs_pt' (ComputableTidilyInPolyTime.fst _ _)))
  have H := ComputableTidilyInPolyTime.foldlWith_spec (par := fun x : FX => (x.1, x.2.1))
    (list := fun x => List.range x.1.outputs.length) (init := tStartT) (step := outStepT)
    (encP := encPS) (encL := encList encUnary) (encA := encUnary) (encB := encTSt)
    hpar hlist tStartT_pt outStepT_pt
    (fun x consumed s => TInv (encFX x).length (x.1.gates.length + consumed.length) s)
    (fun x => by simpa using tStart_inv x) ?_
    (size := fun x => 3000 * ((encFX x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3000 2 (fun _ => le_refl _)) ?_
  · exact ⟨H.1, fun x => by simpa [outFold] using H.2 x⟩
  · intro x consumed s value hpre hs
    obtain ⟨hF, hp, hn⟩ := fx_bounds x
    have hv : value < x.1.outputs.length := by
      have : value ∈ List.range x.1.outputs.length := hpre.subset (by simp)
      simpa using this
    have hc := hpre.length_le
    simp only [List.length_append, List.length_singleton, List.length_range] at hc
    have hg := (gates_length_le x.1).trans hF
    have ho := (outputs_length_le x.1).trans hF
    exact (hs.contrib x.2.1 (x.1.outputs.getD value FT.z0) (cw := .input (x.2.1 + value))
      (GWF_input (by omega)) (by omega)).mono (by simp)
  · intro x consumed s hpre hs
    obtain ⟨hF, hp, hn⟩ := fx_bounds x
    have hc := hpre.length_le
    simp only [List.length_range] at hc
    have hg := (gates_length_le x.1).trans hF
    have ho := (outputs_length_le x.1).trans hF
    exact len_TSt_le hs (by omega)
theorem gateFold_spec : ComputableTidilyInPolyTime gateFold encFX encTSt := by
  have hpar : ComputableTidilyInPolyTime (fun x : FX => (x.1, x.2.1)) encFX encPS := by fun_prop
  have hlen : ComputableTidilyInPolyTime (fun x : FX => x.1.gates.length) encFX encUnary :=
    length_pt' (Circuit.gates_pt' (ComputableTidilyInPolyTime.fst _ _))
  have hlist : ComputableTidilyInPolyTime
      (fun x : FX => (List.range x.1.gates.length).map (fun i => x.1.gates.length - 1 - i)) encFX
      (encList encUnary) := by
    refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hlen) ?_
    have hl' : ComputableTidilyInPolyTime (fun q : FX × ℕ => q.1.1.gates.length) (encPair encFX encUnary)
        encUnary := hlen.comp (ComputableTidilyInPolyTime.fst _ _)
    exact subU_pt (subU_pt hl' (ComputableTidilyInPolyTime.const 1)) (ComputableTidilyInPolyTime.snd _ _)
  have H := ComputableTidilyInPolyTime.foldlWith_spec (par := fun x : FX => (x.1, x.2.1))
    (list := fun x => (List.range x.1.gates.length).map (fun i => x.1.gates.length - 1 - i))
    (init := outFold) (step := gateStepT)
    (encP := encPS) (encL := encList encUnary) (encA := encUnary) (encB := encTSt)
    hpar hlist outFold_spec.1 gateStepT_pt
    (fun x consumed s => TInv (encFX x).length
      (x.1.gates.length + x.1.outputs.length + 4 * consumed.length) s)
    (fun x => by simpa using outFold_spec.2 x) ?_
    (size := fun x => 3000 * ((encFX x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3000 2 (fun _ => le_refl _)) ?_
  · exact H.1
  · intro x consumed s value hpre hs
    obtain ⟨hF, hp, hn⟩ := fx_bounds x
    have hv : value < x.1.gates.length := by
      have : value ∈ (List.range x.1.gates.length).map (fun i => x.1.gates.length - 1 - i) :=
        hpre.subset (by simp)
      simp only [List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, rfl⟩ := this
      omega
    have hc := hpre.length_le
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range] at hc
    have hg := (gates_length_le x.1).trans hF
    have ho := (outputs_length_le x.1).trans hF
    have hmem : x.1.gates.getD value FT.dfltGate ∈ x.1.gates := by
      rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
    have hgw : ∀ w ∈ gW (x.1.gates.getD value FT.dfltGate), (encWire w).length ≤ (encFX x).length :=
      fun w hw => (len_wire_le_circ (gW_mem_allW hmem hw)).trans hF
    exact (hs.gstep x.2.1 value _ hgw (by omega)).mono (by simp; omega)
  · intro x consumed s hpre hs
    obtain ⟨hF, hp, hn⟩ := fx_bounds x
    have hc := hpre.length_le
    simp only [List.length_map, List.length_range] at hc
    have hg := (gates_length_le x.1).trans hF
    have ho := (outputs_length_le x.1).trans hF
    exact len_TSt_le hs (by omega)
theorem flatT_pt : ComputableTidilyInPolyTime (fun x : FX => FT.flatT x.1 x.2.1 x.2.2) encFX encCirc := by
  have e : (fun x : FX => FT.flatT x.1 x.2.1 x.2.2) = fun x => Circuit.mk (gateFold x).1 (gateFold x).2.2 := by
    funext x; exact flatT_eq x.1 x.2.1 x.2.2
  rw [e]
  have h := gateFold_spec
  exact Circuit.mk_pt' (ComputableTidilyInPolyTime.fst' h)
    (ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' h))
theorem flatT_pt' {γ : Type} {encIn : γ ↪ List Bool} {F : γ → Circuit} {p n : γ → ℕ}
    (hF : ComputableTidilyInPolyTime F encIn encCirc) (hp : ComputableTidilyInPolyTime p encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => FT.flatT (F x) (p x) (n x)) encIn encCirc := by
  have h := flatT_pt.comp (hF.prod (hp.prod hn))
  exact h
theorem isZero_eq (z : ℤ) : decide (z = 0) = (encIntBin z).tail.isEmpty := by
  rw [encIntBin_apply, List.tail_cons]
  by_cases h : z = 0
  · subst h; rfl
  · have h1 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h
    have h2 : z.natAbs.bits ≠ [] := by
      intro h3
      have h4 : z.natAbs.size = 0 := by rw [← Nat.size_eq_bits_len, h3]; rfl
      exact h1 (Nat.size_eq_zero.mp h4)
    rw [decide_eq_false h]
    cases hb : z.natAbs.bits with
    | nil => exact absurd hb h2
    | cons _ _ => rfl
theorem isZero_pt : ComputableTidilyInPolyTime (fun z : ℤ => decide (z = 0)) encIntBin encBool := by
  have e : (fun z : ℤ => decide (z = 0)) = fun z => (encIntBin z).tail.isEmpty := funext isZero_eq
  rw [e]
  exact ComputableTidilyInPolyTime.bitsIsEmpty.comp
    (ComputableTidilyInPolyTime.bitsTail.comp (ComputableTidilyInPolyTime.encode encIntBin))
def isZW (w : Wire) : Bool := w.elim (fun _ => false) (fun z => decide (z = 0)) (fun _ => false)
def mOpE (a M : ℕ) (w : Wire) : List Instr :=
  w.elim (fun i => if i < M then [.wire [i]] else [.const 0 1]) (fun z => [.const z 1])
    (fun j => if a + j < M then [.wire [a + j]] else [.const 0 1])
theorem mOpE_eq (a M : ℕ) (w : Wire) : mOpE a M w = mOpC a M w := by
  cases w <;> rfl
def mGateE (a M : ℕ) (g : RingGate) : List Instr :=
  g.elim (fun u v => pcomp (mPairC a M u v) [.add])
    (fun u v => if isZW u = true then pcomp (mOpC a M v) [.neg]
      else pcomp (ppair (mOpC a M u) (pcomp (mOpC a M v) [.neg])) (pcomp [.wire [0, 1]] [.add]))
    (fun u v => pcomp (mPairC a M u v) [.mul])
theorem mGateE_eq (a M : ℕ) (g : RingGate) : mGateE a M g = mGateC a M g := by
  cases g with
  | add u v => rfl
  | mul u v => rfl
  | sub u v =>
    simp only [mGateE, mGateC, RingGate.elim]
    cases u with
    | input i => simp [isZW, Wire.elim]
    | gate j => simp [isZW, Wire.elim]
    | integer z => by_cases hz : z = 0 <;> simp [isZW, Wire.elim, hz]
theorem mChainC_eq (a M : ℕ) (gs : List RingGate) (k : ℕ) :
    mChainC a M gs k = mInitC a M ++
      ((List.range k).map (fun i => mStepC a M i (gs.getD i FT.ofDflt) ++ [.comp])).flatten := by
  induction k with
  | zero => simp [mChainC]
  | succ k ih =>
    rw [mChainC, ih, List.range_succ, List.map_append, List.flatten_append]
    simp [pcomp, List.append_assoc]
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem isZW_pt' {w : γ → Wire} (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => isZW (w x)) encIn encBool := by
  unfold isZW
  exact Wire.elim_pt hw (ComputableTidilyInPolyTime.const _)
    (isZero_pt.comp (ComputableTidilyInPolyTime.snd _ _)) (ComputableTidilyInPolyTime.const _)
theorem mOpC_pt' {a M : γ → ℕ} {w : γ → Wire} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => mOpC (a x) (M x) (w x)) encIn encProg := by
  have e : (fun x => mOpC (a x) (M x) (w x)) = fun x => mOpE (a x) (M x) (w x) :=
    funext fun x => (mOpE_eq _ _ _).symm
  rw [e]
  unfold mOpE
  have hM' : ComputableTidilyInPolyTime (fun q : γ × ℕ => M q.1) (encPair encIn encUnary) encUnary :=
    hM.comp (ComputableTidilyInPolyTime.fst _ _)
  have ha' : ComputableTidilyInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encUnary :=
    ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hz : ComputableTidilyInPolyTime (fun _ : γ × ℕ => ([.const 0 1] : List Instr))
      (encPair encIn encUnary) encProg := ComputableTidilyInPolyTime.const _
  refine Wire.elim_pt hw ?_ ?_ ?_
  · exact ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hM')
      (mdWire1_pt (ComputableTidilyInPolyTime.snd _ _)) hz
  · exact sing (Instr.const_pt' (ComputableTidilyInPolyTime.snd _ _) (ComputableTidilyInPolyTime.const 1))
  · have hj := addU_pt ha' (ComputableTidilyInPolyTime.snd encIn encUnary)
    exact ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' hj hM') (mdWire1_pt hj) hz
theorem mPairC_pt' {a M : γ → ℕ} {u v : γ → Wire} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hu : ComputableTidilyInPolyTime u encIn encWire)
    (hv : ComputableTidilyInPolyTime v encIn encWire) :
    ComputableTidilyInPolyTime (fun x => mPairC (a x) (M x) (u x) (v x)) encIn encProg := by
  unfold mPairC
  exact pcomp_pt' (ppair_pt' (mOpC_pt' ha hM hu) (mOpC_pt' ha hM hv)) (ComputableTidilyInPolyTime.const _)
theorem mGateC_pt' {a M : γ → ℕ} {g : γ → RingGate} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hg : ComputableTidilyInPolyTime g encIn encGate) :
    ComputableTidilyInPolyTime (fun x => mGateC (a x) (M x) (g x)) encIn encProg := by
  have e : (fun x => mGateC (a x) (M x) (g x)) = fun x => mGateE (a x) (M x) (g x) :=
    funext fun x => (mGateE_eq _ _ _).symm
  rw [e]
  unfold mGateE
  have ha' : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => a q.1)
      (encPair encIn (encPair encWire encWire)) encUnary := ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hM' : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => M q.1)
      (encPair encIn (encPair encWire encWire)) encUnary := hM.comp (ComputableTidilyInPolyTime.fst _ _)
  have hu : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => q.2.1)
      (encPair encIn (encPair encWire encWire)) encWire :=
    ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd _ _)
  have hv : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => q.2.2)
      (encPair encIn (encPair encWire encWire)) encWire :=
    ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd _ _)
  refine RingGate.elim_pt hg ?_ ?_ ?_
  · exact pcomp_pt' (mPairC_pt' ha' hM' hu hv) (ComputableTidilyInPolyTime.const _)
  · have hc : ComputableTidilyInPolyTime (fun q : γ × (Wire × Wire) => decide (isZW q.2.1 = true))
        (encPair encIn (encPair encWire encWire)) encBool := by
      simpa only [Bool.decide_eq_true] using isZW_pt' hu
    have hnv := pcomp_pt' (mOpC_pt' ha' hM' hv) (ComputableTidilyInPolyTime.const [Instr.neg])
    exact ComputableTidilyInPolyTime.ite_decide hc hnv
      (pcomp_pt' (ppair_pt' (mOpC_pt' ha' hM' hu) hnv) (ComputableTidilyInPolyTime.const _))
  · exact pcomp_pt' (mPairC_pt' ha' hM' hu hv) (ComputableTidilyInPolyTime.const _)
theorem mStepC_pt' {a M k : γ → ℕ} {g : γ → RingGate} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hk : ComputableTidilyInPolyTime k encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encGate) :
    ComputableTidilyInPolyTime (fun x => mStepC (a x) (M x) (k x) (g x)) encIn encProg := by
  unfold mStepC
  have ha' : ComputableTidilyInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encUnary :=
    ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hM' : ComputableTidilyInPolyTime (fun q : γ × ℕ => M q.1) (encPair encIn encUnary) encUnary :=
    hM.comp (ComputableTidilyInPolyTime.fst _ _)
  have hk' : ComputableTidilyInPolyTime (fun q : γ × ℕ => k q.1) (encPair encIn encUnary) encUnary :=
    hk.comp (ComputableTidilyInPolyTime.fst _ _)
  have hg' : ComputableTidilyInPolyTime (fun q : γ × ℕ => g q.1) (encPair encIn encUnary) encGate :=
    hg.comp (ComputableTidilyInPolyTime.fst _ _)
  have hf : ComputableTidilyInPolyTime (fun q : γ × ℕ =>
      if q.2 = a q.1 + k q.1 then mGateC (a q.1) (M q.1) (g q.1) else [Instr.wire [q.2]])
      (encPair encIn encUnary) encProg :=
    ComputableTidilyInPolyTime.ite_decide (decEq_pt (ComputableTidilyInPolyTime.snd _ _) (addU_pt ha' hk'))
      (mGateC_pt' ha' hM' hg') (mdWire1_pt (ComputableTidilyInPolyTime.snd _ _))
  exact pcomp_pt' (pbundleR_pt hM hf) (mdWireRange_pt hM)
theorem mInitC_pt' {a M : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mInitC (a x) (M x)) encIn encProg := by
  unfold mInitC
  have ha' : ComputableTidilyInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encUnary :=
    ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hf : ComputableTidilyInPolyTime (fun q : γ × ℕ =>
      if q.2 < a q.1 then [Instr.wire [q.2]] else [Instr.const 0 1])
      (encPair encIn encUnary) encProg :=
    ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) ha')
      (mdWire1_pt (ComputableTidilyInPolyTime.snd _ _)) (ComputableTidilyInPolyTime.const _)
  exact pcomp_pt' (pbundleR_pt hM hf) (mdWireRange_pt hM)
theorem mChainC_pt' {a M k : γ → ℕ} {gs : γ → List RingGate}
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hk : ComputableTidilyInPolyTime k encIn encUnary)
    (hgs : ComputableTidilyInPolyTime gs encIn (encList encGate)) :
    ComputableTidilyInPolyTime (fun x => mChainC (a x) (M x) (gs x) (k x)) encIn encProg := by
  have e : (fun x => mChainC (a x) (M x) (gs x) (k x)) = fun x => mInitC (a x) (M x) ++
      ((List.range (k x)).map (fun i => mStepC (a x) (M x) i ((gs x).getD i FT.ofDflt) ++ [.comp])).flatten :=
    funext fun x => mChainC_eq _ _ _ _
  rw [e]
  have ha' : ComputableTidilyInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encUnary :=
    ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hM' : ComputableTidilyInPolyTime (fun q : γ × ℕ => M q.1) (encPair encIn encUnary) encUnary :=
    hM.comp (ComputableTidilyInPolyTime.fst _ _)
  have hgs' : ComputableTidilyInPolyTime (fun q : γ × ℕ => gs q.1) (encPair encIn encUnary)
      (encList encGate) := hgs.comp (ComputableTidilyInPolyTime.fst _ _)
  have hf : ComputableTidilyInPolyTime (fun q : γ × ℕ =>
      mStepC (a q.1) (M q.1) q.2 ((gs q.1).getD q.2 FT.ofDflt) ++ [Instr.comp])
      (encPair encIn encUnary) encProg :=
    ComputableTidilyInPolyTime.listAppend'
      (mStepC_pt' ha' hM' (ComputableTidilyInPolyTime.snd _ _)
        (listGetD_pt' FT.ofDflt hgs' (ComputableTidilyInPolyTime.snd _ _)))
      (ComputableTidilyInPolyTime.const _)
  exact ComputableTidilyInPolyTime.listAppend' (mInitC_pt' ha hM) (mdFlatR_pt hk hf)
theorem mOutC_pt' {a M b : γ → ℕ} {outs : γ → List Wire}
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (houts : ComputableTidilyInPolyTime outs encIn (encList encWire))
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mOutC (a x) (M x) (outs x) (b x)) encIn encProg := by
  unfold mOutC
  have ha' : ComputableTidilyInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encUnary :=
    ha.comp (ComputableTidilyInPolyTime.fst _ _)
  have hM' : ComputableTidilyInPolyTime (fun q : γ × ℕ => M q.1) (encPair encIn encUnary) encUnary :=
    hM.comp (ComputableTidilyInPolyTime.fst _ _)
  have ho' : ComputableTidilyInPolyTime (fun q : γ × ℕ => outs q.1) (encPair encIn encUnary)
      (encList encWire) := houts.comp (ComputableTidilyInPolyTime.fst _ _)
  have hf : ComputableTidilyInPolyTime (fun q : γ × ℕ =>
      mOpC (a q.1) (M q.1) ((outs q.1).getD q.2 (.integer 0))) (encPair encIn encUnary) encProg :=
    mOpC_pt' ha' hM' (listGetD_pt' (Wire.integer 0) ho' (ComputableTidilyInPolyTime.snd _ _))
  exact pcomp_pt' (pbundleR_pt hb hf) (mdWireRange_pt hb)
end
theorem mOfFlat_pt' {γ : Type} {encIn : γ ↪ List Bool} {F : γ → Circuit} {a b : γ → ℕ}
    (hF : ComputableTidilyInPolyTime F encIn encCirc) (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => M.mOfFlat (F x) (a x) (b x)) encIn encProg := by
  unfold M.mOfFlat
  have hG := Circuit.gates_pt' hF
  have hL := length_pt' hG
  have hM := addU_pt ha hL
  exact pcomp_pt' (mChainC_pt' ha hM hL hG) (mOutC_pt' ha hM (Circuit.outputs_pt' hF) hb)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
open AlmostLinear
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
def t2O (N : ℕ) (es : List ℕ) : ℕ := al1N N es + es.length * al1N N es
def t2S (N L : ℕ) (es : List ℕ) (j : ℕ) : ℕ := j * (al1W N es * L)
def t2Par (N L : ℕ) (es : List ℕ) : ℕ := al1N N es + t2S N L es es.sum
def t2Fix (N L : ℕ) (es : List ℕ) : ℕ := al1N N es + al1W N es * L
def t2BI (N : ℕ) (es : List ℕ) : ℕ := 3 * cpowN 2 es.length (N + 1)
def t2BR (es : List ℕ) (h : ℕ) : List ℕ := al1MB (al1AI es h) (List.replicate (es.length + 1) 1)
def t2CR (N : ℕ) (es : List ℕ) (h : ℕ) : List ℕ := al1PR N es h ++ [cpowN 2 (es.sum - h) (N + 1)]
def splitT (ds gs : List ℕ) : List ℕ × List ℕ :=
  ((ds.zip gs).map (fun p => p.2 % p.1), (ds.zip gs).map (fun p => p.2 / p.1))
def t2Arr (N L : ℕ) (es : List ℕ) (h o : ℕ) : ℕ :=
  encC (4 * N + 4) (t2BR es h) (splitT (t2CR N es h) (digitsF (al1R N es h) (o / L))).2 *
      (al1N N es * L) +
    (encC (4 * N + 4) (t2CR N es h) (splitT (t2CR N es h) (digitsF (al1R N es h) (o / L))).1 * L +
      o % L)
def t2PE (es : List ℕ) (h : ℕ) : List ℕ :=
  (List.range es.length).map (fun i => min (es.getD i 0) (h - (es.take i).sum)) ++ [es.sum - h]
def t2W (N : ℕ) (es : List ℕ) (h i : ℕ) : ℕ :=
  if i < es.length then cpowN 2 (es.take i).sum (N + 1) else cpowN 2 h (N + 1)
theorem t2BR_eq (es : List ℕ) (h : ℕ) : t2BR es h = basisMomentBlockRadices es h := by
  rw [t2BR, basisMomentBlockRadices, momentBoxRadices_eq, activeIndex_eq]; rfl
theorem splitT_eq (ds gs : List ℕ) : splitT ds gs = splitMomentDigits ds gs := by
  induction ds generalizing gs with
  | nil => cases gs <;> rfl
  | cons d ds ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      simp only [splitT, List.zip_cons_cons, List.map_cons, splitMomentDigits]
      rw [← ih]; rfl
theorem partialExponents_eq (es : List ℕ) (h : ℕ) : partialExponents es h =
    (List.range es.length).map fun i => min (es.getD i 0) (h - (es.take i).sum) := by
  apply List.map_injective_iff.mpr (Nat.pow_right_injective (le_refl 2))
  rw [partialExponents_pow, partialRadices_eq, List.map_map]; rfl
theorem ofFn_chainExponent (es : List ℕ) (h : ℕ) : List.ofFn (chainExponent es h) = t2PE es h := by
  have e : List.ofFn (chainExponent es h) = chainExponents es h := by
    apply List.ext_getElem
    · simp [chainExponents_length]
    · intro i h1 h2
      simp only [List.getElem_ofFn, chainExponent]
      rw [List.getElem?_eq_getElem h2]; rfl
  rw [e, chainExponents, partialExponents_eq]; rfl
theorem ofFn_getD (β : List ℕ) (n : ℕ) :
    List.ofFn (fun i : Fin n => β.getD i.val 0) = (List.range n).map (fun i => β.getD i 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp
theorem evState_closed (L : ℕ) (es : List ℕ) (k : ℕ) : mBasisEvaluationState L es k =
    ((List.range k).map (fun i => k - 1 - i)).flatMap (mBasisEvaluationStage L es) ++
      [.wire (List.range (cPar L es + 2 ^ es.sum * L))] ++ List.replicate k .comp := by
  induction k with
  | zero => simp [mBasisEvaluationState]
  | succ k ih =>
    rw [mBasisEvaluationState, ih, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatMap_cons, List.replicate_succ']
    have e : ((fun i => k + 1 - 1 - i) ∘ Nat.succ) = fun i => k - 1 - i := by
      funext i; simp only [Function.comp_apply]; omega
    rw [e]
    simp [pcomp, List.append_assoc]
theorem ptState_closed (L : ℕ) (es : List ℕ) (k : ℕ) : mBasisPrefixTransposeState L es k =
    [.wire (List.range (cPar L es + 2 ^ es.sum * L))] ++
      (List.range k).flatMap (fun i => mBasisPrefixTransposeStage L es i ++ [.comp]) := by
  induction k with
  | zero => simp [mBasisPrefixTransposeState]
  | succ k ih =>
    rw [mBasisPrefixTransposeState, ih, List.range_succ, List.flatMap_append]
    simp [pcomp, List.append_assoc]
theorem card_past0 (L : ℕ) (es : List ℕ) : HasEnum.card (BasisPastMoments L es 0) = 0 := by
  show HasEnum.card (Σ j : Fin 0, BasisMomentIndex es j.val × Fin L) = 0
  rw [card_sig]; rfl
theorem prep_closed (L : ℕ) (es : List ℕ) (k : ℕ) : mPrepareBasisMoments L es k =
    ppair [.wire (List.range (cOrig es))] [.const 0 0] ++
      (List.range k).flatMap (fun i => pcomp (ppair [.wire (List.range (cOrig es + sigOff L es i))]
        (mBasisMomentArrayCircuit L es i)) (mAppendPreparationCircuit L es i) ++ [.comp]) := by
  induction k with
  | zero => simp [mPrepareBasisMoments]
  | succ k ih =>
    rw [mPrepareBasisMoments, ih, List.range_succ, List.flatMap_append]
    simp [pcomp, List.append_assoc]
def gBC (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  if (esOK N es && decide (h < es.sum)) then mBasisCoordinateCircuit L es h else []
def t2SeedTI (N : ℕ) (es : List ℕ) (i : ℕ) : List Instr :=
  mPartialWire (t2O N es) ((List.range (al1N N es + al1N N es)).map fun o =>
    if o < al1N N es then o
    else if i < es.length then al1N N es + i * al1N N es + (o - al1N N es) else t2O N es)
def t2SeedTC (N L : ℕ) (es : List ℕ) (h i : ℕ) : List Instr :=
  pcomp (t2SeedTI N es i) (mDeformedTargetCircuit (al1N N es) L (t2W N es h i))
def t2SeedDI (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (ppair
      (mPartialWire (t2O N es) ((List.range (al1N N es * L)).map fun o =>
        if o % L = 0 then o / L else t2O N es))
      (pbundle ((List.range (es.length + 1)).map (t2SeedTC N L es h))))
    [.wire (List.range ((al1N N es + (es.length + 1) * al1N N es) * L))]
def t2Seed (N L : ℕ) (es : List ℕ) (h : ℕ) (β : List ℕ) : List Instr :=
  pcomp (t2SeedDI N L es h)
    (mTruncatedLift L (mDyadicProductCircuit (al1N N es) (es.length + 1) (t2PE es h)
      ((List.range (es.length + 1)).map fun i => β.getD i 0)))
def t2BcCore (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire (List.range (t2Fix N L es + al1N N es * L))]
    (mOfFlat (FT.flatT (flatten (mFlattenBlockCircuit (t2Fix N L es) (al1N N es) L (gBC N L es h)))
        (t2Fix N L es) (al1N N es * L))
      (t2Fix N L es + al1N N es * L) (al1N N es * L))
def t2BCT (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire ((List.range (t2Fix N L es + al1N N es * L)).map fun o =>
      if o < t2Fix N L es then o else t2Fix N L es + revI L (o - t2Fix N L es))]
    (pcomp (t2BcCore N L es h) [.wire ((List.range (al1N N es * L)).map (revI L))])
def t2BlockT (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire (List.range (t2Fix N L es + al1N N es * L))]
    (pcomp (t2BCT N L es h) [.wire (List.range (al1N N es * L))])
def t2Sel (N L : ℕ) (es : List ℕ) (h o : ℕ) : ℕ :=
  if o < al1N N es then o
  else if o < t2Fix N L es then o + t2S N L es h
  else t2Par N L es + (o - t2Fix N L es)
def t2PTStage (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  ppair [.wire (List.range (t2Par N L es))]
    (pcomp [.wire ((List.range (t2Fix N L es + al1N N es * L)).map (t2Sel N L es h))]
      (t2BlockT N L es h))
def t2PTState (N L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  [.wire (List.range (t2Par N L es + al1N N es * L))] ++
    (List.range k).flatMap (fun i => t2PTStage N L es i ++ [.comp])
def t2PTCircuit (N L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  pcomp (t2PTState N L es k) [.wire ((List.range (al1N N es * L)).map (t2Par N L es + ·))]
def t2Hankel (N L : ℕ) (es : List ℕ) : List Instr :=
  ppair [.wire (List.range (t2Par N L es))]
    (pcomp [.wire ((List.range (al1N N es + al1N N es * L)).map fun o =>
        if o < al1N N es then o else t2Par N L es + (o - al1N N es))]
      (mTruncatedHankelCircuit (al1N N es) L))
def t2MBC (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (t2Hankel N L es) (t2PTCircuit N L es h)
def t2Prev (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  mPartialWire (t2O N es + t2S N L es h) ((List.range (t2Par N L es)).map fun o =>
    if o < al1N N es then o
    else if o - al1N N es < t2S N L es h then t2O N es + (o - al1N N es)
    else t2O N es + t2S N L es h)
def t2FromMem (N L : ℕ) (es : List ℕ) (h : ℕ) (β : List ℕ) : List Instr :=
  pcomp (ppair (t2Prev N L es h) (pcomp [.wire (List.range (t2O N es))] (t2Seed N L es h β)))
    (t2MBC N L es h)
def t2Array (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (t2BI N es)).map fun k => t2FromMem N L es h (digitsF (t2BR es h) k)))
    [.wire ((List.range (al1W N es * L)).map (t2Arr N L es h))]
def t2PrepStep (N L : ℕ) (es : List ℕ) (i : ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range (t2O N es + t2S N L es i))] (t2Array N L es i))
    [.wire (List.range (t2O N es + t2S N L es (i + 1)))]
def t2Prep (N L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  ppair [.wire (List.range (t2O N es))] [.const 0 0] ++
    (List.range k).flatMap (fun i => t2PrepStep N L es i ++ [.comp])
def t2EvStage (N L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  ppair [.wire (List.range (t2Par N L es))]
    (pcomp [.wire ((List.range (t2Fix N L es + al1N N es * L)).map (t2Sel N L es h))] (gBC N L es h))
def t2EvState (N L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  ((List.range k).map (fun i => k - 1 - i)).flatMap (t2EvStage N L es) ++
    [.wire (List.range (t2Par N L es + al1N N es * L))] ++ List.replicate k .comp
def t2Two (N L : ℕ) (es : List ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire (List.range (t2O N es))] (t2Prep N L es es.sum))
      [.wire ((List.range (al1N N es * L)).map (t2O N es + ·))])
    (pcomp [.wire ((List.range (t2Par N L es + al1N N es * L)).map fun o =>
        if o < al1N N es then o else es.length * al1N N es + o)]
      (pcomp (t2EvState N L es es.sum) [.wire ((List.range (al1N N es * L)).map (t2Par N L es + ·))]))
section
variable {N : ℕ} {es : List ℕ} (hg : esOK N es = true)
include hg
theorem t2O_eq : t2O N es = cOrig es := by rw [t2O, al1N_eq hg]; rfl
theorem cMI_eq {j : ℕ} (hj : j < es.sum) : cMI es j = al1W N es := (al1W_eq hg hj).symm
theorem sigOff_eq (L : ℕ) {j : ℕ} (hj : j ≤ es.sum) : sigOff L es j = t2S N L es j := by
  induction j with
  | zero => simp [sigOff, t2S]
  | succ j ih =>
    rw [sigOff, ih (by omega), cMI_eq hg (by omega)]
    simp only [t2S]; ring
theorem t2Par_eq (L : ℕ) : t2Par N L es = cPar L es := by
  rw [t2Par, cPar, sigOff_eq hg L le_rfl, al1N_eq hg]
theorem t2Fix_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) : t2Fix N L es = cFix L es h := by
  rw [t2Fix, cFix, al1N_eq hg, cMI_eq hg hh]
theorem t2BI_eq {h : ℕ} (hh : h < es.sum) : t2BI N es = cBI es h := by
  show 3 * cpowN 2 es.length (N + 1) = basisMomentBlockCount es h
  rw [basisMomentBlockCount_eq es h hh, cpowN_eq]
  have := (esOK_iff N es).mp hg
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (this.trans (by omega))
theorem t2CR_eq {h : ℕ} (hh : h ≤ es.sum) : t2CR N es h = chainRadices es h := by
  rw [t2CR, chainRadices, al1PR_eq hg, al1_cp hg (Nat.sub_le _ _)]
theorem t2Arr_eq (L : ℕ) {h o : ℕ} (hh : h < es.sum) (ho : o < cMI es h * L) :
    t2Arr N L es h o = arrT L es h o := by
  have hq : o / L < cMI es h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ho)
  have hv := basisMomentSplit_valid es h hh
    ⟨MixedRadix.digits (basisMomentRadices es h) (o / L),
      (mem_digitBox_iff _ _).2 (MixedRadix.valid_digits _ _ hq)⟩
  have h1 := MixedRadix.encode_lt_capacity _ _ hv.1
  have h2 := MixedRadix.encode_lt_capacity _ _ hv.2
  rw [chainRadices_capacity es h hh.le] at h1
  change _ < basisMomentBlockCount es h at h2
  rw [basisMomentBlockCount_eq es h hh] at h2
  simp only [basisMomentLocalDigits, basisMomentBlockDigits] at h1 h2
  have hpow : 2 ^ (es.length + es.sum) ≤ N := (esOK_iff N es).mp hg
  have hS : 2 ^ es.sum ≤ 2 ^ (es.length + es.sum) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : 2 ^ es.length ≤ 2 ^ (es.length + es.sum) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold t2Arr arrT
  rw [t2BR_eq, t2CR_eq hg hh.le, al1R_eq hg, digitsF_eq, splitT_eq, al1N_eq hg,
    encC_of_lt (lt_of_lt_of_le h1 (by omega)), encC_of_lt (lt_of_lt_of_le h2 (by omega))]
theorem t2W_eq {h : ℕ} (hh : h ≤ es.sum) (i : ℕ) : t2W N es h i = seedW es h i := by
  unfold t2W seedW
  split_ifs
  · have := List.sum_take_add_sum_drop es i
    exact al1_cp hg (by omega)
  · exact al1_cp hg hh
theorem gBC_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) : gBC N L es h = mBasisCoordinateCircuit L es h := by
  simp [gBC, hg, hh]
theorem t2SeedTI_eq (i : ℕ) : t2SeedTI N es i = mSeedTI es i := by
  unfold t2SeedTI mSeedTI; rw [t2O_eq hg, al1N_eq hg]
theorem t2SeedTC_eq (L : ℕ) {h : ℕ} (hh : h ≤ es.sum) (i : ℕ) : t2SeedTC N L es h i = mSeedTC L es h i := by
  unfold t2SeedTC mSeedTC; rw [t2SeedTI_eq hg, al1N_eq hg, t2W_eq hg hh]
theorem t2SeedDI_eq (L : ℕ) {h : ℕ} (hh : h ≤ es.sum) : t2SeedDI N L es h = mSeedDI L es h := by
  have e : t2SeedTC N L es h = mSeedTC L es h := funext fun i => t2SeedTC_eq hg L hh i
  unfold t2SeedDI mSeedDI; rw [e, t2O_eq hg, al1N_eq hg]
theorem t2Seed_eq (L : ℕ) {h : ℕ} (hh : h ≤ es.sum) (β : List ℕ) : t2Seed N L es h β = mSeed L es h β := by
  unfold t2Seed mSeed; rw [t2SeedDI_eq hg L hh, al1N_eq hg, ← ofFn_chainExponent, ofFn_getD]
theorem t2BcCore_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) : t2BcCore N L es h = mBcCore L es h := by
  unfold t2BcCore mBcCore bcG bcF
  rw [gBC_eq hg L hh, t2Fix_eq hg L hh, al1N_eq hg]
  try rfl
theorem t2BCT_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) :
    t2BCT N L es h = mBasisCoordinateTransposeCircuit L es h := by
  unfold t2BCT mBasisCoordinateTransposeCircuit; rw [t2BcCore_eq hg L hh, t2Fix_eq hg L hh, al1N_eq hg]
theorem t2BlockT_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) :
    t2BlockT N L es h = mBasisCoordinateBlockTranspose L es h := by
  unfold t2BlockT mBasisCoordinateBlockTranspose; rw [t2BCT_eq hg L hh, t2Fix_eq hg L hh, al1N_eq hg]
theorem t2Sel_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) : t2Sel N L es h = selT L es h := by
  funext o
  unfold t2Sel selT; rw [al1N_eq hg, t2Fix_eq hg L hh, ← sigOff_eq hg L hh.le, t2Par_eq hg]
theorem t2PTStage_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) :
    t2PTStage N L es h = mBasisPrefixTransposeStage L es h := by
  unfold t2PTStage mBasisPrefixTransposeStage
  rw [t2Par_eq hg, t2Sel_eq hg L hh, t2BlockT_eq hg L hh, t2Fix_eq hg L hh, al1N_eq hg]
theorem t2PTState_eq (L : ℕ) {k : ℕ} (hk : k ≤ es.sum) :
    t2PTState N L es k = mBasisPrefixTransposeState L es k := by
  rw [ptState_closed]
  unfold t2PTState
  rw [t2Par_eq hg, al1N_eq hg]
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [t2PTStage_eq hg L (by have := List.mem_range.mp hi; omega)]
theorem t2PTCircuit_eq (L : ℕ) {k : ℕ} (hk : k ≤ es.sum) :
    t2PTCircuit N L es k = mBasisPrefixTransposeCircuit L es k := by
  unfold t2PTCircuit mBasisPrefixTransposeCircuit; rw [t2PTState_eq hg L hk, t2Par_eq hg, al1N_eq hg]
theorem t2Hankel_eq (L : ℕ) : t2Hankel N L es = mBasisMomentHankelStage L es := by
  unfold t2Hankel mBasisMomentHankelStage; rw [t2Par_eq hg, al1N_eq hg]
theorem t2MBC_eq (L : ℕ) {h : ℕ} (hh : h ≤ es.sum) : t2MBC N L es h = mBasisMomentBlockCircuit L es h := by
  unfold t2MBC mBasisMomentBlockCircuit; rw [t2Hankel_eq hg, t2PTCircuit_eq hg L hh]
theorem t2Prev_eq (L : ℕ) {h : ℕ} (hh : h ≤ es.sum) :
    t2Prev N L es h = mPreviousEvaluationDataCircuit L es h := by
  unfold t2Prev mPreviousEvaluationDataCircuit
  rw [t2O_eq hg, ← sigOff_eq hg L hh, t2Par_eq hg, al1N_eq hg]
theorem t2FromMem_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) (β : List ℕ) :
    t2FromMem N L es h β = mBasisMomentBlockFromMemory L es h β := by
  unfold t2FromMem mBasisMomentBlockFromMemory
  rw [t2Prev_eq hg L hh.le, t2O_eq hg, t2Seed_eq hg L hh.le, t2MBC_eq hg L hh.le]
theorem t2Array_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) :
    t2Array N L es h = mBasisMomentArrayCircuit L es h := by
  have e1 : (List.range (t2BI N es)).map (fun k => t2FromMem N L es h (digitsF (t2BR es h) k)) =
      (List.range (cBI es h)).map (fun k =>
        mBasisMomentBlockFromMemory L es h (MixedRadix.digits (basisMomentBlockRadices es h) k)) := by
    rw [t2BI_eq hg hh]
    apply List.map_congr_left
    intro k _
    rw [t2FromMem_eq hg L hh, digitsF_eq, t2BR_eq]
  have e2 : (List.range (al1W N es * L)).map (t2Arr N L es h) =
      (List.range (cMI es h * L)).map (arrT L es h) := by
    rw [← cMI_eq hg hh]
    apply List.map_congr_left
    intro o ho
    exact t2Arr_eq hg L hh (List.mem_range.mp ho)
  unfold t2Array mBasisMomentArrayCircuit
  rw [e1, e2]
theorem t2PrepStep_eq (L : ℕ) {i : ℕ} (hi : i < es.sum) :
    t2PrepStep N L es i = pcomp (ppair [.wire (List.range (cOrig es + sigOff L es i))]
      (mBasisMomentArrayCircuit L es i)) (mAppendPreparationCircuit L es i) := by
  unfold t2PrepStep mAppendPreparationCircuit
  rw [t2O_eq hg, ← sigOff_eq hg L hi.le, ← sigOff_eq hg L hi, t2Array_eq hg L hi]
theorem t2Prep_eq (L : ℕ) {k : ℕ} (hk : k ≤ es.sum) : t2Prep N L es k = mPrepareBasisMoments L es k := by
  rw [prep_closed]
  unfold t2Prep
  rw [t2O_eq hg]
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [t2PrepStep_eq hg L (by have := List.mem_range.mp hi; omega)]
theorem t2EvStage_eq (L : ℕ) {h : ℕ} (hh : h < es.sum) :
    t2EvStage N L es h = mBasisEvaluationStage L es h := by
  unfold t2EvStage mBasisEvaluationStage
  rw [t2Par_eq hg, t2Sel_eq hg L hh, gBC_eq hg L hh, t2Fix_eq hg L hh, al1N_eq hg]
theorem t2EvState_eq (L : ℕ) {k : ℕ} (hk : k ≤ es.sum) :
    t2EvState N L es k = mBasisEvaluationState L es k := by
  rw [evState_closed]
  unfold t2EvState
  rw [t2Par_eq hg, al1N_eq hg]
  congr 2
  apply List.flatMap_congr
  intro i hi
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rw [t2EvStage_eq hg L (by omega)]
theorem t2Two_eq (L : ℕ) : t2Two N L es = mTwoPassCircuit L es := by
  unfold t2Two mTwoPassCircuit mBasisEvaluationCircuit
  rw [t2Prep_eq hg L le_rfl, t2EvState_eq hg L le_rfl, t2O_eq hg, t2Par_eq hg, al1N_eq hg]
end
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
open AlmostLinear
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem lft {α : Type} {encA : α ↪ List Bool} {f : γ → α} (hf : ComputableTidilyInPolyTime f encIn encA) :
    ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1) (encPair encIn encUnary) encA :=
  hf.comp (ComputableTidilyInPolyTime.fst encIn encUnary)
theorem sndU : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encUnary :=
  ComputableTidilyInPolyTime.snd encIn encUnary
theorem natIte' {c : γ → Prop} [∀ x, Decidable (c x)] {a b : γ → ℕ}
    (hc : ComputableTidilyInPolyTime (fun x => decide (c x)) encIn encBool)
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => if c x then a x else b x) encIn encUnary :=
  ComputableTidilyInPolyTime.ite_decide hc ha hb
theorem cU (n : ℕ) : ComputableTidilyInPolyTime (fun _ : γ => n) encIn encUnary :=
  ComputableTidilyInPolyTime.const n
theorem revI_pt' {q t : γ → ℕ} (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (ht : ComputableTidilyInPolyTime t encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => revI (q x) (t x)) encIn encUnary := by
  unfold revI
  exact add_pt (sub_pt hq (add_pt (unary_mod_pt' ht hq) (cU 1))) (mul_pt hq (unary_div_pt' ht hq))
theorem splitT_pt' {ds gs : γ → List ℕ} (hds : ComputableTidilyInPolyTime ds encIn (encList encUnary))
    (hgs : ComputableTidilyInPolyTime gs encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => splitT (ds x) (gs x)) encIn
      (encPair (encList encUnary) (encList encUnary)) := by
  unfold splitT
  have hz := (ComputableTidilyInPolyTime.zip encUnary encUnary).comp (hds.prod hgs)
  have hmod : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.2 % p.1) (encPair encUnary encUnary) encUnary :=
    unary_mod_pt' (ComputableTidilyInPolyTime.snd _ _) (ComputableTidilyInPolyTime.fst _ _)
  have hdiv : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.2 / p.1) (encPair encUnary encUnary) encUnary :=
    unary_div_pt' (ComputableTidilyInPolyTime.snd _ _) (ComputableTidilyInPolyTime.fst _ _)
  have h1 := (ComputableTidilyInPolyTime.map hmod).comp hz
  have h2 := (ComputableTidilyInPolyTime.map hdiv).comp hz
  exact h1.prod h2
theorem gen_mFlattenBlock_pt' {c n q : γ → ℕ} {C : γ → List Instr}
    (hc : ComputableTidilyInPolyTime c encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hC : ComputableTidilyInPolyTime C encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mFlattenBlockCircuit (c x) (n x) (q x) (C x)) encIn encProg := by
  have h := mFlattenBlockCircuit_pt.comp ((hc.prod (hn.prod hq)).prod hC)
  exact h
theorem gen_mTruncatedHankel_pt' {n q : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hq : ComputableTidilyInPolyTime q encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mTruncatedHankelCircuit (n x) (q x)) encIn encProg := by
  have h := mTruncatedHankelCircuit_pt.comp (hn.prod hq)
  exact h
variable {N L : γ → ℕ} {es : γ → List ℕ}
theorem t2O_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2O (N x) (es x)) encIn encUnary := by
  unfold t2O
  exact add_pt (al1N_pt' hN hes) (mul_pt (length_pt' hes) (al1N_pt' hN hes))
theorem t2S_pt {j : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2S (N x) (L x) (es x) (j x)) encIn encUnary := by
  unfold t2S
  exact mul_pt hj (mul_pt (al1W_pt' hN hes) hL)
theorem t2Par_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2Par (N x) (L x) (es x)) encIn encUnary := by
  unfold t2Par
  exact add_pt (al1N_pt' hN hes) (t2S_pt hN hL hes (listSum_pt' hes))
theorem t2Fix_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2Fix (N x) (L x) (es x)) encIn encUnary := by
  unfold t2Fix
  exact add_pt (al1N_pt' hN hes) (mul_pt (al1W_pt' hN hes) hL)
theorem t2BI_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2BI (N x) (es x)) encIn encUnary := by
  unfold t2BI
  exact mul_pt (cU 3) (cpowN_pt' (cU 2) (length_pt' hes) (add_pt hN (cU 1)))
theorem t2BR_pt {h : γ → ℕ} (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2BR (es x) (h x)) encIn (encList encUnary) := by
  unfold t2BR
  exact al1MB_pt' (al1AI_pt' hes hh)
    (ComputableTidilyInPolyTime.replicate (add_pt (length_pt' hes) (cU 1)) (cU 1))
theorem t2CR_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2CR (N x) (es x) (h x)) encIn (encList encUnary) := by
  unfold t2CR
  exact ComputableTidilyInPolyTime.listAppend' (al1PR_pt' hN hes hh)
    (sing' (cpowN_pt' (cU 2) (sub_pt (listSum_pt' hes) hh) (add_pt hN (cU 1))))
theorem t2Arr_pt {h o : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) (ho : ComputableTidilyInPolyTime o encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2Arr (N x) (L x) (es x) (h x) (o x)) encIn encUnary := by
  unfold t2Arr
  have hC : ComputableTidilyInPolyTime (fun x => 4 * N x + 4) encIn encUnary :=
    add_pt (mul_pt (cU 4) hN) (cU 4)
  have hCR := t2CR_pt hN hes hh
  have hsp := splitT_pt' hCR (digitsF_pt' (al1R_pt' hN hes hh) (unary_div_pt' ho hL))
  exact add_pt (mul_pt (encC_pt' hC (t2BR_pt hes hh) (ComputableTidilyInPolyTime.snd' hsp))
      (mul_pt (al1N_pt' hN hes) hL))
    (add_pt (mul_pt (encC_pt' hC hCR (ComputableTidilyInPolyTime.fst' hsp)) hL) (unary_mod_pt' ho hL))
theorem t2PE_pt {h : γ → ℕ} (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2PE (es x) (h x)) encIn (encList encUnary) := by
  have e : (fun x => t2PE (es x) (h x)) = fun x =>
      (List.range (es x).length).map (fun i => (es x).getD i 0 - ((es x).getD i 0 - (h x - ((es x).take i).sum)))
        ++ [(es x).sum - h x] := by
    funext x
    unfold t2PE
    congr 1
    apply List.map_congr_left
    intro i _
    omega
  rw [e]
  refine ComputableTidilyInPolyTime.listAppend' ?_ (sing' (sub_pt (listSum_pt' hes) hh))
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hes)) ?_
  have hg := listGetD_pt' 0 (lft hes) sndU
  have hs := listSum_pt' (ComputableTidilyInPolyTime.listTakeWithInput (lft hes) sndU)
  exact sub_pt hg (sub_pt hg (sub_pt (lft hh) hs))
theorem t2W_pt {h i : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2W (N x) (es x) (h x) (i x)) encIn encUnary := by
  unfold t2W
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' hi (length_pt' hes))
    (cpowN_pt' (cU 2) (listSum_pt' (ComputableTidilyInPolyTime.listTakeWithInput hes hi)) (add_pt hN (cU 1)))
    (cpowN_pt' (cU 2) hh (add_pt hN (cU 1)))
theorem t2Sel_pt {h o : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) (ho : ComputableTidilyInPolyTime o encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2Sel (N x) (L x) (es x) (h x) (o x)) encIn encUnary := by
  unfold t2Sel
  have hP := al1N_pt' hN hes
  have hF := t2Fix_pt hN hL hes
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' ho hP) ho
    (natIte' (ComputableTidilyInPolyTime.unary_lt' ho hF) (add_pt ho (t2S_pt hN hL hes hh))
      (add_pt (t2Par_pt hN hL hes) (sub_pt ho hF)))
theorem gBC_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => gBC (N x) (L x) (es x) (h x)) encIn encProg := by
  have h := mBasisCoordinateCircuit_pt.comp (hN.prod (hL.prod (hes.prod hh)))
  exact h
theorem t2SeedTI_pt {i : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2SeedTI (N x) (es x) (i x)) encIn encProg := by
  unfold t2SeedTI
  have hP := al1N_pt' hN hes
  have hO := t2O_pt hN hes
  refine mPartialWire_pt' hO (tab_pt (add_pt hP hP) ?_)
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' sndU (lft hP)) sndU
    (natIte' (ComputableTidilyInPolyTime.unary_lt' (lft hi) (lft (length_pt' hes)))
      (add_pt (add_pt (lft hP) (mul_pt (lft hi) (lft hP))) (sub_pt sndU (lft hP))) (lft hO))
theorem t2SeedTC_pt {h i : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2SeedTC (N x) (L x) (es x) (h x) (i x)) encIn encProg := by
  unfold t2SeedTC
  exact pcomp_pt' (t2SeedTI_pt hN hes hi)
    (mDeformedTargetCircuit_pt' (al1N_pt' hN hes) hL (t2W_pt hN hes hh hi))
theorem t2SeedDI_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2SeedDI (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2SeedDI
  have hP := al1N_pt' hN hes
  have hO := t2O_pt hN hes
  have hlen := length_pt' hes
  refine pcomp_pt' (ppair_pt' (mPartialWire_pt' hO (tab_pt (mul_pt hP hL) ?_))
    (pbundleR_pt (add_pt hlen (cU 1)) (t2SeedTC_pt (lft hN) (lft hL) (lft hes) (lft hh) sndU)))
    (mdWireRange_pt (mul_pt (add_pt hP (mul_pt (add_pt hlen (cU 1)) hP)) hL))
  exact natIte' (decEq_pt (unary_mod_pt' sndU (lft hL)) (cU 0)) (unary_div_pt' sndU (lft hL)) (lft hO)
theorem t2Seed_pt {h : γ → ℕ} {β : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (hβ : ComputableTidilyInPolyTime β encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2Seed (N x) (L x) (es x) (h x) (β x)) encIn encProg := by
  unfold t2Seed
  have hl1 := add_pt (length_pt' hes) (cU 1)
  have hb : ComputableTidilyInPolyTime (fun x => (List.range ((es x).length + 1)).map fun i => (β x).getD i 0)
      encIn (encList encUnary) :=
    tab_pt hl1 (listGetD_pt' 0 (lft hβ) sndU)
  exact pcomp_pt' (t2SeedDI_pt hN hL hes hh)
    (mTruncatedLift_pt' hL (mDyadicProductCircuit_pt' (al1N_pt' hN hes) hl1 (t2PE_pt hes hh) hb))
theorem t2BcCore_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2BcCore (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2BcCore
  have hP := al1N_pt' hN hes
  have hF := t2Fix_pt hN hL hes
  have hPL := mul_pt hP hL
  have hFl := flatten_pt' (gen_mFlattenBlock_pt' hF hP hL (gBC_pt hN hL hes hh))
  exact pcomp_pt' (mdWireRange_pt (add_pt hF hPL))
    (mOfFlat_pt' (flatT_pt' hFl hF hPL) (add_pt hF hPL) hPL)
theorem t2BCT_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2BCT (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2BCT
  have hP := al1N_pt' hN hes
  have hF := t2Fix_pt hN hL hes
  have hPL := mul_pt hP hL
  refine pcomp_pt' (wireTab_pt (add_pt hF hPL) ?_)
    (pcomp_pt' (t2BcCore_pt hN hL hes hh) (wireTab_pt hPL (revI_pt' (lft hL) sndU)))
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' sndU (lft hF)) sndU
    (add_pt (lft hF) (revI_pt' (lft hL) (sub_pt sndU (lft hF))))
theorem t2BlockT_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2BlockT (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2BlockT
  have hPL := mul_pt (al1N_pt' hN hes) hL
  exact pcomp_pt' (mdWireRange_pt (add_pt (t2Fix_pt hN hL hes) hPL))
    (pcomp_pt' (t2BCT_pt hN hL hes hh) (mdWireRange_pt hPL))
theorem t2PTStage_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2PTStage (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2PTStage
  have hPL := mul_pt (al1N_pt' hN hes) hL
  exact ppair_pt' (mdWireRange_pt (t2Par_pt hN hL hes))
    (pcomp_pt' (wireTab_pt (add_pt (t2Fix_pt hN hL hes) hPL)
      (t2Sel_pt (lft hN) (lft hL) (lft hes) (lft hh) sndU)) (t2BlockT_pt hN hL hes hh))
theorem t2PTCircuit_pt {k : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2PTCircuit (N x) (L x) (es x) (k x)) encIn encProg := by
  unfold t2PTCircuit t2PTState
  have hPL := mul_pt (al1N_pt' hN hes) hL
  have hPar := t2Par_pt hN hL hes
  have hfm : ComputableTidilyInPolyTime (fun x => (List.range (k x)).flatMap
      (fun i => t2PTStage (N x) (L x) (es x) i ++ [Instr.comp])) encIn encProg :=
    ComputableTidilyInPolyTime.flatMapWithInput (ComputableTidilyInPolyTime.range.comp hk)
      (app (t2PTStage_pt (lft hN) (lft hL) (lft hes) sndU) (cP _))
  exact pcomp_pt' (app (mdWireRange_pt (add_pt hPar hPL)) hfm) (wireTab_pt hPL (add_pt (lft hPar) sndU))
theorem t2Hankel_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2Hankel (N x) (L x) (es x)) encIn encProg := by
  unfold t2Hankel
  have hP := al1N_pt' hN hes
  have hPar := t2Par_pt hN hL hes
  refine ppair_pt' (mdWireRange_pt hPar)
    (pcomp_pt' (wireTab_pt (add_pt hP (mul_pt hP hL)) ?_) (gen_mTruncatedHankel_pt' hP hL))
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' sndU (lft hP)) sndU
    (add_pt (lft hPar) (sub_pt sndU (lft hP)))
theorem t2Prev_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2Prev (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2Prev
  have hP := al1N_pt' hN hes
  have hO := t2O_pt hN hes
  have hS := t2S_pt hN hL hes hh
  refine mPartialWire_pt' (add_pt hO hS) (tab_pt (t2Par_pt hN hL hes) ?_)
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' sndU (lft hP)) sndU
    (natIte' (ComputableTidilyInPolyTime.unary_lt' (sub_pt sndU (lft hP)) (lft hS))
      (add_pt (lft hO) (sub_pt sndU (lft hP))) (add_pt (lft hO) (lft hS)))
theorem t2FromMem_pt {h : γ → ℕ} {β : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (hβ : ComputableTidilyInPolyTime β encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2FromMem (N x) (L x) (es x) (h x) (β x)) encIn encProg := by
  unfold t2FromMem t2MBC
  exact pcomp_pt' (ppair_pt' (t2Prev_pt hN hL hes hh)
      (pcomp_pt' (mdWireRange_pt (t2O_pt hN hes)) (t2Seed_pt hN hL hes hh hβ)))
    (pcomp_pt' (t2Hankel_pt hN hL hes) (t2PTCircuit_pt hN hL hes hh))
theorem t2Array_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2Array (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2Array
  have hd := digitsF_pt' (t2BR_pt (lft hes) (lft hh)) sndU
  exact pcomp_pt' (pbundleR_pt (t2BI_pt hN hes)
      (t2FromMem_pt (lft hN) (lft hL) (lft hes) (lft hh) hd))
    (wireTab_pt (mul_pt (al1W_pt' hN hes) hL) (t2Arr_pt (lft hN) (lft hL) (lft hes) (lft hh) sndU))
theorem t2PrepStep_pt {i : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2PrepStep (N x) (L x) (es x) (i x)) encIn encProg := by
  unfold t2PrepStep
  have hO := t2O_pt hN hes
  exact pcomp_pt' (ppair_pt' (mdWireRange_pt (add_pt hO (t2S_pt hN hL hes hi))) (t2Array_pt hN hL hes hi))
    (mdWireRange_pt (add_pt hO (t2S_pt hN hL hes (add_pt hi (cU 1)))))
theorem t2Prep_pt {k : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2Prep (N x) (L x) (es x) (k x)) encIn encProg := by
  unfold t2Prep
  have hfm : ComputableTidilyInPolyTime (fun x => (List.range (k x)).flatMap
      (fun i => t2PrepStep (N x) (L x) (es x) i ++ [Instr.comp])) encIn encProg :=
    ComputableTidilyInPolyTime.flatMapWithInput (ComputableTidilyInPolyTime.range.comp hk)
      (app (t2PrepStep_pt (lft hN) (lft hL) (lft hes) sndU) (cP _))
  exact app (ppair_pt' (mdWireRange_pt (t2O_pt hN hes)) (cP _)) hfm
theorem t2EvStage_pt {h : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2EvStage (N x) (L x) (es x) (h x)) encIn encProg := by
  unfold t2EvStage
  have hPL := mul_pt (al1N_pt' hN hes) hL
  exact ppair_pt' (mdWireRange_pt (t2Par_pt hN hL hes))
    (pcomp_pt' (wireTab_pt (add_pt (t2Fix_pt hN hL hes) hPL)
      (t2Sel_pt (lft hN) (lft hL) (lft hes) (lft hh) sndU)) (gBC_pt hN hL hes hh))
theorem t2EvState_pt {k : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary))
    (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => t2EvState (N x) (L x) (es x) (k x)) encIn encProg := by
  unfold t2EvState
  have hl : ComputableTidilyInPolyTime (fun x => (List.range (k x)).map (fun i => k x - 1 - i)) encIn
      (encList encUnary) :=
    tab_pt hk (sub_pt (sub_pt (lft hk) (cU 1)) sndU)
  have hfm : ComputableTidilyInPolyTime (fun x => ((List.range (k x)).map (fun i => k x - 1 - i)).flatMap
      (t2EvStage (N x) (L x) (es x))) encIn encProg :=
    ComputableTidilyInPolyTime.flatMapWithInput hl (t2EvStage_pt (lft hN) (lft hL) (lft hes) sndU)
  exact app (app hfm (mdWireRange_pt (add_pt (t2Par_pt hN hL hes) (mul_pt (al1N_pt' hN hes) hL))))
    (ComputableTidilyInPolyTime.replicate hk (ComputableTidilyInPolyTime.const Instr.comp))
theorem t2Two_pt (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => t2Two (N x) (L x) (es x)) encIn encProg := by
  unfold t2Two
  have hP := al1N_pt' hN hes
  have hPL := mul_pt hP hL
  have hO := t2O_pt hN hes
  have hPar := t2Par_pt hN hL hes
  refine pcomp_pt' (ppair_pt' (pcomp_pt' (mdWireRange_pt hO) (t2Prep_pt hN hL hes (listSum_pt' hes)))
      (wireTab_pt hPL (add_pt (lft hO) sndU)))
    (pcomp_pt' (wireTab_pt (add_pt hPar hPL) ?_)
      (pcomp_pt' (t2EvState_pt hN hL hes (listSum_pt' hes)) (wireTab_pt hPL (add_pt (lft hPar) sndU))))
  exact natIte' (ComputableTidilyInPolyTime.unary_lt' sndU (lft hP)) sndU
    (add_pt (mul_pt (lft (length_pt' hes)) (lft hP)) sndU)
end
theorem mTwoPassCircuit_pt :
    ComputableTidilyInPolyTime
      (fun x : ℕ × ℕ × List ℕ => if esOK x.1 x.2.2 then mTwoPassCircuit x.2.1 x.2.2 else [])
      (encPair encUnary (encPair encUnary (encList encUnary))) encProg := by
  have e : (fun x : ℕ × ℕ × List ℕ => if esOK x.1 x.2.2 then mTwoPassCircuit x.2.1 x.2.2 else []) =
      fun x => if esOK x.1 x.2.2 then t2Two x.1 x.2.1 x.2.2 else [] := by
    funext x
    split
    · rename_i hc
      exact (t2Two_eq hc x.2.1).symm
    · rfl
  rw [e]
  have hN : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List ℕ => x.1)
      (encPair encUnary (encPair encUnary (encList encUnary))) encUnary := ComputableTidilyInPolyTime.fst _ _
  have hL : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List ℕ => x.2.1)
      (encPair encUnary (encPair encUnary (encList encUnary))) encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List ℕ => x.2.2)
      (encPair encUnary (encPair encUnary (encList encUnary))) (encList encUnary) := by fun_prop
  exact ComputableTidilyInPolyTime.cond (esOK_pt' hN hes) (t2Two_pt hN hL hes)
    (ComputableTidilyInPolyTime.const _)
end AlmostLinearModComp.Composition.PF
end
section

end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition M AlmostLinear
def capS (N : ℕ) (es : List ℕ) : ℕ := cpowN 2 es.sum (N + 1)
def dycG (N : ℕ) (es : List ℕ) : List Instr :=
  pcomp
    (ppair
      (ppair [.wire (List.range (capS N es))]
        (pcomp [.wire (List.range (capS N es + capS N es))]
          (pcomp (mDigitTargetsCircuit (capS N es) es)
            [.wire (List.range (es.length * capS N es))])))
      (pcomp [.wire ((List.range (capS N es)).map fun i => capS N es + (capS N es + i))]
        (if esOK N es then mSourceCircuit es else [])))
    (pcomp (if esOK N es then mTwoPassCircuit (digitPrecisionL (capR N es)) es else [])
      [.wire ((List.range (capS N es)).map fun i =>
        i * digitPrecisionL (capR N es) + digitDegreeL (capR N es))])
theorem dycG_eq {N : ℕ} {es : List ℕ} (h : esOK N es = true) :
    dycG N es = mDyadicCompositionCircuit es := by
  unfold dycG mDyadicCompositionCircuit mDyadicCompositionPrepare capS
  rw [two_pow_sum_eq h, capR_eq h, if_pos h, if_pos h]
theorem dycG_pt : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => dycG x.1 x.2)
    (encPair encUnary (encList encUnary)) encProg := by
  have hN : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => x.1) (encPair encUnary (encList encUnary))
      encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => x.2) (encPair encUnary (encList encUnary))
      (encList encUnary) := by fun_prop
  have hS : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => capS x.1 x.2)
      (encPair encUnary (encList encUnary)) encUnary :=
    cpowN_pt' (by fun_prop) (listSum_pt' hes) (by fun_prop)
  have hR : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => capR x.1 x.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := capR_pt' hN hes
  have hD : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => digitDegreeL (capR x.1 x.2))
      (encPair encUnary (encList encUnary)) encUnary := digitDegreeL_pt' hR
  have hP : ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => digitPrecisionL (capR x.1 x.2))
      (encPair encUnary (encList encUnary)) encUnary :=
    add_pt hD (ComputableTidilyInPolyTime.const 1)
  have hsrc : ComputableTidilyInPolyTime
      (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mSourceCircuit x.2 else [])
      (encPair encUnary (encList encUnary)) encProg := mSourceCircuit_pt
  have htp : ComputableTidilyInPolyTime
      (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mTwoPassCircuit (digitPrecisionL (capR x.1 x.2)) x.2
        else []) (encPair encUnary (encList encUnary)) encProg :=
    mTwoPassCircuit_pt.comp (hN.prod (hP.prod hes))
  unfold dycG
  refine pcomp_pt' (ppair_pt' (ppair_pt' (wireRange_pt hS)
      (pcomp_pt' (wireRange_pt (add_pt hS hS))
        (pcomp_pt' (mDigitTargetsCircuit_pt' hS hes) (wireRange_pt (mul_pt (length_pt' hes) hS)))))
      (pcomp_pt' (wireTab_pt hS ?_) hsrc))
    (pcomp_pt' htp (wireTab_pt hS ?_))
  · exact add_pt (hS.comp (ComputableTidilyInPolyTime.fst _ _))
      (add_pt (hS.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
  · exact add_pt (mul_pt (ComputableTidilyInPolyTime.snd _ _) (hP.comp (ComputableTidilyInPolyTime.fst _ _)))
      (hD.comp (ComputableTidilyInPolyTime.fst _ _))
theorem mDyadicCompositionCircuit_pt :
    ComputableTidilyInPolyTime
      (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mDyadicCompositionCircuit x.2 else [])
      (encPair encUnary (encList encUnary)) encProg := by
  have e : (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mDyadicCompositionCircuit x.2 else []) =
      fun x => if esOK x.1 x.2 then dycG x.1 x.2 else [] := by
    funext x
    split_ifs with h
    exacts [(dycG_eq h).symm, rfl]
  rw [e]
  exact ComputableTidilyInPolyTime.cond (esOK_pt' (by fun_prop) (by fun_prop)) dycG_pt (cP _)
def clogStep (n y : ℕ) : ℕ := y + if cpowN 2 y (n + 1) < n then 1 else 0
def clogN (n : ℕ) : ℕ := (clogStep n)^[n] 0
theorem clog_iter (n i : ℕ) : (clogStep n)^[i] 0 = min i (Nat.clog 2 n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold clogStep cpowN
    by_cases hi : i < Nat.clog 2 n
    · have h1 : min i (Nat.clog 2 n) = i := min_eq_left hi.le
      have h2 : 2 ^ i < n := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
      rw [h1, min_eq_left (show 2 ^ i ≤ n + 1 by omega), if_pos h2]
      omega
    · have h1 : min i (Nat.clog 2 n) = Nat.clog 2 n := min_eq_right (by omega)
      have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      have h3 : ¬ min (2 ^ Nat.clog 2 n) (n + 1) < n := by
        rw [not_lt]; exact le_min h2 (by omega)
      rw [h1, if_neg h3]
      omega
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.pow_pos (n := n) (by norm_num : 0 < 2)
    omega
theorem clogN_eq (n : ℕ) : clogN n = Nat.clog 2 n := by
  rw [clogN, clog_iter, min_eq_right]
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (le_two_pow n)
theorem clogN_pt : ComputableTidilyInPolyTime clogN encUnary encUnary := by
  have e : clogN = fun n => (clogStep n)^[n] 0 := rfl
  rw [e]
  have hstep : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => clogStep p.1 p.2) (encPair encUnary encUnary)
      encUnary := by
    unfold clogStep
    exact add_pt (by fun_prop) (ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) (by fun_prop))
      (ComputableTidilyInPolyTime.const 1) (ComputableTidilyInPolyTime.const 0))
  exact ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encUnary) (encState := encUnary) (par := fun n : ℕ => n) (count := fun n => n)
    (init := fun _ => 0) (step := clogStep) (encPar := encUnary)
    ComputableTidilyInPolyTime.id' ComputableTidilyInPolyTime.id' (ComputableTidilyInPolyTime.const 0)
    hstep (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x y => by
      simp only [clogStep, encUnary_apply, List.length_replicate]
      split <;> omega)
def sqrtStep (x y : ℕ) : ℕ := y + if (y + 1) * (y + 1) ≤ x then 1 else 0
theorem sqrt_iter (x i : ℕ) : (sqrtStep x)^[i] 0 = min i (Nat.sqrt x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold sqrtStep
    by_cases hi : i < Nat.sqrt x
    · have h1 : min i (Nat.sqrt x) = i := min_eq_left hi.le
      have h2 : (i + 1) * (i + 1) ≤ x := Nat.le_sqrt.1 hi
      rw [h1, if_pos h2]
      omega
    · have h1 : min i (Nat.sqrt x) = Nat.sqrt x := min_eq_right (by omega)
      have h3 : ¬ (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ x := by
        rw [not_le]; exact Nat.lt_succ_sqrt x
      rw [h1, if_neg h3]
      omega
def sqrtN (x : ℕ) : ℕ := (sqrtStep x)^[x] 0
theorem sqrtN_eq (x : ℕ) : sqrtN x = Nat.sqrt x := by
  rw [sqrtN, sqrt_iter, min_eq_right (Nat.sqrt_le_self x)]
theorem sqrtN_pt : ComputableTidilyInPolyTime sqrtN encUnary encUnary := by
  have e : sqrtN = fun n => (sqrtStep n)^[n] 0 := rfl
  rw [e]
  have hstep : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => sqrtStep p.1 p.2) (encPair encUnary encUnary)
      encUnary := by
    unfold sqrtStep
    exact add_pt (by fun_prop) (ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_le' (mul_pt (by fun_prop) (by fun_prop)) (by fun_prop))
      (ComputableTidilyInPolyTime.const 1) (ComputableTidilyInPolyTime.const 0))
  exact ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encUnary) (encState := encUnary) (par := fun n : ℕ => n) (count := fun n => n)
    (init := fun _ => 0) (step := sqrtStep) (encPar := encUnary)
    ComputableTidilyInPolyTime.id' ComputableTidilyInPolyTime.id' (ComputableTidilyInPolyTime.const 0)
    hstep (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x y => by
      simp only [sqrtStep, encUnary_apply, List.length_replicate]
      split <;> omega)
theorem optimizedExponents_pt : ComputableTidilyInPolyTime optimizedExponents encUnary (encList encUnary) := by
  have e : optimizedExponents = fun k =>
      List.replicate (k % (sqrtN ((k - 1) / 2) + 1)) (k / (sqrtN ((k - 1) / 2) + 1) + 1) ++
        List.replicate ((sqrtN ((k - 1) / 2) + 1) - k % (sqrtN ((k - 1) / 2) + 1))
          (k / (sqrtN ((k - 1) / 2) + 1)) := by
    funext k
    rw [sqrtN_eq]; rfl
  rw [e]
  have hm : ComputableTidilyInPolyTime (fun k : ℕ => sqrtN ((k - 1) / 2) + 1) encUnary encUnary :=
    add_pt (sqrtN_pt.comp (by fun_prop)) (ComputableTidilyInPolyTime.const 1)
  exact ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.replicate (by fun_prop) (add_pt (by fun_prop) (ComputableTidilyInPolyTime.const 1)))
    (ComputableTidilyInPolyTime.replicate (sub_pt hm (by fun_prop)) (by fun_prop))
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem mPaddedModulusCircuit_pt' {n N : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hN : ComputableTidilyInPolyTime N encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPaddedModulusCircuit (n x) (N x)) encIn encProg := by
  have e : (fun x => mPaddedModulusCircuit (n x) (N x)) = fun x =>
      mPartialWire (n x) ((List.range (N x)).map fun i =>
        if N x - n x ≤ i then (if i - (N x - n x) < n x then i - (N x - n x) else n x) else n x) := by
    funext x
    simp only [mPaddedModulusCircuit, ite_and]
  rw [e]
  refine mPartialWire_pt' hn (tab_pt hN ?_)
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_le' (by fun_prop)
    (by fun_prop)) (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt'
      (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop)
theorem mPaddedCompositionCircuit_pt' {n N : γ → ℕ} {C : γ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hC : ComputableTidilyInPolyTime C encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mPaddedCompositionCircuit (n x) (N x) (C x)) encIn encProg := by
  unfold mPaddedCompositionCircuit mPaddedCompositionInput
  refine pcomp_pt' (ppair_pt' (wireRange_pt hn) (pcomp_pt' (pcomp_pt' (ppair_pt'
      (pcomp_pt' (wireRange_pt hn) (mPaddedModulusCircuit_pt' hn hN))
      (ppair_pt' (pcomp_pt' (wireTab_pt hn (by fun_prop)) (mResize_pt' hn hN))
        (pcomp_pt' (wireTab_pt hn (by fun_prop)) (mResize_pt' hn hN)))) hC)
      (mResize_pt' hN (mul_pt (ComputableTidilyInPolyTime.const 2) hn))))
    (mMonicReductionCircuit_pt.comp hn)
end
theorem pow_clog_le (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by simpa using h)
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 n = c + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
    rw [hc] at h1 ⊢
    rw [pow_succ]
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
    omega
  · have : n = 1 := by omega
    subst this
    simp
def topG (n : ℕ) : List Instr :=
  mPaddedCompositionCircuit n (cpowN 2 (clogN n) (2 * n + 1))
    (if esOK (8 * n * n) (optimizedExponents (clogN n))
      then mDyadicCompositionCircuit (optimizedExponents (clogN n)) else [])
theorem optimizedExponents_esOK (n : ℕ) (hn : 0 < n) :
    esOK (8 * n * n) (optimizedExponents (Nat.clog 2 n)) = true := by
  rw [esOK_iff, optimizedExponents_sum, optimizedExponents_length]
  have hk : optimizedParameterCount (Nat.clog 2 n) ≤ Nat.clog 2 n + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h | h
    · rw [h]; simp
    · have := optimizedParameterCount_le _ h; omega
  have hp := pow_clog_le n hn
  calc 2 ^ (optimizedParameterCount (Nat.clog 2 n) + Nat.clog 2 n)
      ≤ 2 ^ (2 * Nat.clog 2 n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n := by ring
    _ ≤ 2 * (2 * n) * (2 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hp
    _ = 8 * n * n := by ring
theorem mUniversal_eq (n : ℕ) :
    mUniversalOptimizedModularCompositionCircuit n = if n = 0 then [.const 0 n] else topG n := by
  unfold mUniversalOptimizedModularCompositionCircuit mOptimizedModularCompositionCircuit
    mPowerOfTwoCompositionCircuit mOptimizedDyadicCompositionCircuit
  split_ifs with h
  · rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero h
    unfold topG paddingSize
    rw [clogN_eq, cpowN_eq ((pow_clog_le n hn).trans (by omega)), if_pos (optimizedExponents_esOK n hn)]
theorem optExpClog_pt : ComputableTidilyInPolyTime (fun n => optimizedExponents (clogN n)) encUnary
      (encList encUnary) := optimizedExponents_pt.comp clogN_pt
theorem padSize_pt : ComputableTidilyInPolyTime (fun n => cpowN 2 (clogN n) (2 * n + 1)) encUnary encUnary :=
    cpowN_pt' (ComputableTidilyInPolyTime.const 2) clogN_pt
      (add_pt (mul_pt (ComputableTidilyInPolyTime.const 2) ComputableTidilyInPolyTime.id')
        (ComputableTidilyInPolyTime.const 1))
theorem h8_pt : ComputableTidilyInPolyTime (fun n : ℕ => 8 * n * n) encUnary encUnary :=
  mul_pt (mul_pt (ComputableTidilyInPolyTime.const 8) ComputableTidilyInPolyTime.id')
    ComputableTidilyInPolyTime.id'
theorem dyadicTop_pt : ComputableTidilyInPolyTime (fun n => if esOK (8 * n * n) (optimizedExponents (clogN n))
      then mDyadicCompositionCircuit (optimizedExponents (clogN n)) else []) encUnary encProg := by
  have h := mDyadicCompositionCircuit_pt.comp (h8_pt.prod optExpClog_pt)
  exact h
theorem topG_pt : ComputableTidilyInPolyTime topG encUnary encProg := by
  have h := mPaddedCompositionCircuit_pt' (n := fun n => n) ComputableTidilyInPolyTime.id' padSize_pt dyadicTop_pt
  exact h
theorem mUniversal_pt :
    ComputableTidilyInPolyTime mUniversalOptimizedModularCompositionCircuit encUnary encProg := by
  have e : mUniversalOptimizedModularCompositionCircuit =
      fun n => if n = 0 then [.const 0 n] else topG n := funext mUniversal_eq
  rw [e]
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt ComputableTidilyInPolyTime.id'
    (ComputableTidilyInPolyTime.const 0))
    (sing (Instr.const_pt' (ComputableTidilyInPolyTime.const 0) ComputableTidilyInPolyTime.id')) topG_pt
end AlmostLinearModComp.Composition.PF
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF
theorem mUniversalOptimizedModularCompositionCircuit_poly :
    Turing.MultiTapeTM.ComputableInPolyTime mUniversalOptimizedModularCompositionCircuit
      encUnary encProg :=
  Turing.MultiTapeTM.ComputableInPolyTime.of_tidy PF.mUniversal_pt
end AlmostLinearModComp.Composition.M
end


