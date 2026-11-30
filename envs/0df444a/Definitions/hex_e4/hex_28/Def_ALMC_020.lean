-- Prove2me | Definitions.hex_e4.hex_28.Def_ALMC_020
-- name    : ALMC_020
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:55:14.467608+00:00
-- url     : https://prove2.me/theorems/e4280d38-5930-43bd-b478-4a5626d589e0
-- title:
--   Almost-linear modular composition library, part 020
-- statement:
--   Part `ALMC_020` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.PF.PolyEnc`, `Solutions.PF.PolySize`, `Solutions.PF.PolyStep`, `Solutions.PF.PolyFlatten`, `Solutions.PF.PolyWord`, `Solutions.PF.PolyBuild`, `Solutions.PF.PolyFBase`, `Solutions.PF.PolyFNat`, `Solutions.PF.PolyFShared` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_019`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_94.hex_65.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListToBits
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_d7.hex_4c.Def_AlmostLinearModComp_Composition_Uniformity
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_4a.hex_48.Def_ALMC_019

section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
abbrev WCode := (Bool × Bool) × (ℕ × ℤ)
abbrev encWCode : WCode ↪ List Bool := encPair (encPair encBool encBool) (encPair encUnary encIntBin)
def wcode : Wire → WCode
  | .input i => ((false, false), (i, 0))
  | .integer z => ((false, true), (0, z))
  | .gate k => ((true, false), (k, 0))
theorem wcode_injective : Function.Injective wcode := by
  intro a b h
  cases a <;> cases b <;> simp_all [wcode]
def encWire : Wire ↪ List Bool :=
  ⟨fun w => encWCode (wcode w), fun _ _ h => wcode_injective (encWCode.injective h)⟩
theorem encWire_apply (w : Wire) : encWire w = encWCode (wcode w) := rfl
def _root_.AlmostLinearModComp.Composition.Wire.elim {β : Type} (fi : ℕ → β) (fz : ℤ → β) (fg : ℕ → β) : Wire → β
  | .input i => fi i
  | .integer z => fz z
  | .gate k => fg k
theorem wcode_pt : ComputableTidilyInPolyTime wcode encWire encWCode := ComputableTidilyInPolyTime.of_eq fun _ => rfl
theorem wire_input_pt : ComputableTidilyInPolyTime Wire.input encUnary encWire :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encWCode)
    (f := fun i : ℕ => (((false, false), (i, (0 : ℤ))) : WCode)) (by fun_prop) (fun _ => rfl)
theorem wire_integer_pt : ComputableTidilyInPolyTime Wire.integer encIntBin encWire :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encWCode)
    (f := fun z : ℤ => (((false, true), ((0 : ℕ), z)) : WCode)) (by fun_prop) (fun _ => rfl)
theorem wire_gate_pt : ComputableTidilyInPolyTime Wire.gate encUnary encWire :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encWCode)
    (f := fun i : ℕ => (((true, false), (i, (0 : ℤ))) : WCode)) (by fun_prop) (fun _ => rfl)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem Wire.input_pt' {f : γ → ℕ} (h : ComputableTidilyInPolyTime f encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => Wire.input (f x)) encIn encWire := wire_input_pt.comp h
@[fun_prop] theorem Wire.integer_pt' {f : γ → ℤ} (h : ComputableTidilyInPolyTime f encIn encIntBin) :
    ComputableTidilyInPolyTime (fun x => Wire.integer (f x)) encIn encWire := wire_integer_pt.comp h
@[fun_prop] theorem Wire.gate_pt' {f : γ → ℕ} (h : ComputableTidilyInPolyTime f encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => Wire.gate (f x)) encIn encWire := wire_gate_pt.comp h
theorem Wire.elim_pt {β : Type} {encB : β ↪ List Bool} {w : γ → Wire}
    {fi : γ → ℕ → β} {fz : γ → ℤ → β} {fg : γ → ℕ → β}
    (hw : ComputableTidilyInPolyTime w encIn encWire)
    (hi : ComputableTidilyInPolyTime (fun p : γ × ℕ => fi p.1 p.2) (encPair encIn encUnary) encB)
    (hz : ComputableTidilyInPolyTime (fun p : γ × ℤ => fz p.1 p.2) (encPair encIn encIntBin) encB)
    (hg : ComputableTidilyInPolyTime (fun p : γ × ℕ => fg p.1 p.2) (encPair encIn encUnary) encB) :
    ComputableTidilyInPolyTime (fun x => (w x).elim (fi x) (fz x) (fg x)) encIn encB := by
  have hc : ComputableTidilyInPolyTime (fun x => wcode (w x)) encIn encWCode := wcode_pt.comp hw
  have e : (fun x => (w x).elim (fi x) (fz x) (fg x)) = fun x =>
      if (wcode (w x)).1.1 then fg x (wcode (w x)).2.1
      else if (wcode (w x)).1.2 then fz x (wcode (w x)).2.2 else fi x (wcode (w x)).2.1 := by
    funext x; cases w x <;> rfl
  rw [e]
  have h11 : ComputableTidilyInPolyTime (fun x => (wcode (w x)).1.1) encIn encBool := by fun_prop
  have h12 : ComputableTidilyInPolyTime (fun x => (wcode (w x)).1.2) encIn encBool := by fun_prop
  have h21 : ComputableTidilyInPolyTime (fun x => (wcode (w x)).2.1) encIn encUnary := by fun_prop
  have h22 : ComputableTidilyInPolyTime (fun x => (wcode (w x)).2.2) encIn encIntBin := by fun_prop
  exact ComputableTidilyInPolyTime.cond h11 (hg.comp (ComputableTidilyInPolyTime.id'.prod h21))
    (ComputableTidilyInPolyTime.cond h12 (hz.comp (ComputableTidilyInPolyTime.id'.prod h22))
      (hi.comp (ComputableTidilyInPolyTime.id'.prod h21)))
end
abbrev GCode := (Bool × Bool) × (Wire × Wire)
abbrev encGCode : GCode ↪ List Bool := encPair (encPair encBool encBool) (encPair encWire encWire)
def gcode : RingGate → GCode
  | .add a b => ((false, false), (a, b))
  | .sub a b => ((false, true), (a, b))
  | .mul a b => ((true, false), (a, b))
theorem gcode_injective : Function.Injective gcode := by
  intro a b h
  cases a <;> cases b <;> simp_all [gcode]
def encGate : RingGate ↪ List Bool :=
  ⟨fun g => encGCode (gcode g), fun _ _ h => gcode_injective (encGCode.injective h)⟩
theorem encGate_apply (g : RingGate) : encGate g = encGCode (gcode g) := rfl
def _root_.AlmostLinearModComp.Composition.RingGate.elim {β : Type} (fa fs fm : Wire → Wire → β) : RingGate → β
  | .add a b => fa a b
  | .sub a b => fs a b
  | .mul a b => fm a b
theorem gcode_pt : ComputableTidilyInPolyTime gcode encGate encGCode := ComputableTidilyInPolyTime.of_eq fun _ => rfl
theorem gate_add_pt : ComputableTidilyInPolyTime (fun p : Wire × Wire => RingGate.add p.1 p.2)
    (encPair encWire encWire) encGate :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encGCode)
    (f := fun p : Wire × Wire => (((false, false), p) : GCode)) (by fun_prop) (fun _ => rfl)
theorem gate_sub_pt : ComputableTidilyInPolyTime (fun p : Wire × Wire => RingGate.sub p.1 p.2)
    (encPair encWire encWire) encGate :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encGCode)
    (f := fun p : Wire × Wire => (((false, true), p) : GCode)) (by fun_prop) (fun _ => rfl)
theorem gate_mul_pt : ComputableTidilyInPolyTime (fun p : Wire × Wire => RingGate.mul p.1 p.2)
    (encPair encWire encWire) encGate :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encGCode)
    (f := fun p : Wire × Wire => (((true, false), p) : GCode)) (by fun_prop) (fun _ => rfl)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem RingGate.add_pt' {a b : γ → Wire} (ha : ComputableTidilyInPolyTime a encIn encWire)
    (hb : ComputableTidilyInPolyTime b encIn encWire) : ComputableTidilyInPolyTime (fun x => RingGate.add (a x) (b x)) encIn encGate := by
  have h := gate_add_pt.comp (ha.prod hb)
  exact h
@[fun_prop] theorem RingGate.sub_pt' {a b : γ → Wire} (ha : ComputableTidilyInPolyTime a encIn encWire)
    (hb : ComputableTidilyInPolyTime b encIn encWire) : ComputableTidilyInPolyTime (fun x => RingGate.sub (a x) (b x)) encIn encGate := by
  have h := gate_sub_pt.comp (ha.prod hb)
  exact h
@[fun_prop] theorem RingGate.mul_pt' {a b : γ → Wire} (ha : ComputableTidilyInPolyTime a encIn encWire)
    (hb : ComputableTidilyInPolyTime b encIn encWire) : ComputableTidilyInPolyTime (fun x => RingGate.mul (a x) (b x)) encIn encGate := by
  have h := gate_mul_pt.comp (ha.prod hb)
  exact h
theorem RingGate.elim_pt {β : Type} {encB : β ↪ List Bool} {g : γ → RingGate}
    {fa fs fm : γ → Wire → Wire → β}
    (hg : ComputableTidilyInPolyTime g encIn encGate)
    (ha : ComputableTidilyInPolyTime (fun p : γ × (Wire × Wire) => fa p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encWire encWire)) encB)
    (hs : ComputableTidilyInPolyTime (fun p : γ × (Wire × Wire) => fs p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encWire encWire)) encB)
    (hm : ComputableTidilyInPolyTime (fun p : γ × (Wire × Wire) => fm p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encWire encWire)) encB) :
    ComputableTidilyInPolyTime (fun x => (g x).elim (fa x) (fs x) (fm x)) encIn encB := by
  have hc : ComputableTidilyInPolyTime (fun x => gcode (g x)) encIn encGCode := gcode_pt.comp hg
  have e : (fun x => (g x).elim (fa x) (fs x) (fm x)) = fun x =>
      if (gcode (g x)).1.1 then fm x (gcode (g x)).2.1 (gcode (g x)).2.2
      else if (gcode (g x)).1.2 then fs x (gcode (g x)).2.1 (gcode (g x)).2.2
      else fa x (gcode (g x)).2.1 (gcode (g x)).2.2 := by
    funext x; cases g x <;> rfl
  rw [e]
  have h11 : ComputableTidilyInPolyTime (fun x => (gcode (g x)).1.1) encIn encBool := by fun_prop
  have h12 : ComputableTidilyInPolyTime (fun x => (gcode (g x)).1.2) encIn encBool := by fun_prop
  have h2 : ComputableTidilyInPolyTime (fun x => (gcode (g x)).2) encIn (encPair encWire encWire) := by fun_prop
  exact ComputableTidilyInPolyTime.cond h11 (hm.comp (ComputableTidilyInPolyTime.id'.prod h2))
    (ComputableTidilyInPolyTime.cond h12 (hs.comp (ComputableTidilyInPolyTime.id'.prod h2))
      (ha.comp (ComputableTidilyInPolyTime.id'.prod h2)))
end
abbrev CCode := List RingGate × List Wire
abbrev encCCode : CCode ↪ List Bool := encPair (encList encGate) (encList encWire)
def ccode (c : Circuit) : CCode := (c.gates, c.outputs)
def encCirc : Circuit ↪ List Bool :=
  ⟨fun c => encCCode (ccode c), fun a b h => by
    have := encCCode.injective h
    cases a; cases b; simp_all [ccode]⟩
theorem encCirc_apply (c : Circuit) : encCirc c = encCCode (c.gates, c.outputs) := rfl
theorem circ_mk_pt : ComputableTidilyInPolyTime (fun p : CCode => Circuit.mk p.1 p.2) encCCode encCirc :=
  ComputableTidilyInPolyTime.of_eq fun _ => rfl
theorem ccode_pt : ComputableTidilyInPolyTime ccode encCirc encCCode := ComputableTidilyInPolyTime.of_eq fun _ => rfl
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem Circuit.mk_pt' {g : γ → List RingGate} {o : γ → List Wire}
    (hg : ComputableTidilyInPolyTime g encIn (encList encGate)) (ho : ComputableTidilyInPolyTime o encIn (encList encWire)) :
    ComputableTidilyInPolyTime (fun x => Circuit.mk (g x) (o x)) encIn encCirc := by
  have h := circ_mk_pt.comp (hg.prod ho)
  exact h
@[fun_prop] theorem Circuit.gates_pt' {c : γ → Circuit} (hc : ComputableTidilyInPolyTime c encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => (c x).gates) encIn (encList encGate) :=
  ComputableTidilyInPolyTime.fst' (f := fun x => ccode (c x)) (ccode_pt.comp hc)
@[fun_prop] theorem Circuit.outputs_pt' {c : γ → Circuit} (hc : ComputableTidilyInPolyTime c encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => (c x).outputs) encIn (encList encWire) :=
  ComputableTidilyInPolyTime.snd' (f := fun x => ccode (c x)) (ccode_pt.comp hc)
end
abbrev ICode := ℕ × (List ℕ × (ℤ × (ℕ × Circuit)))
abbrev encICode : ICode ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encIntBin (encPair encUnary encCirc)))
def icode : Instr → ICode
  | .wire t => (0, (t, (0, (0, cnil))))
  | .const z b => (1, ([], (z, (b, cnil))))
  | .add => (2, ([], (0, (0, cnil))))
  | .neg => (3, ([], (0, (0, cnil))))
  | .mul => (4, ([], (0, (0, cnil))))
  | .comp => (5, ([], (0, (0, cnil))))
  | .pair => (6, ([], (0, (0, cnil))))
  | .bundle k => (7, ([], (0, (k, cnil))))
  | .flat F => (8, ([], (0, (0, F))))
theorem icode_injective : Function.Injective icode := by
  intro a b h
  cases a <;> cases b <;> simp_all [icode]
def encInstr : Instr ↪ List Bool :=
  ⟨fun i => encICode (icode i), fun _ _ h => icode_injective (encICode.injective h)⟩
theorem encInstr_apply (i : Instr) : encInstr i = encICode (icode i) := rfl
abbrev encProg : List Instr ↪ List Bool := encList encInstr
def Instr.elim {β : Type} (fw : List ℕ → β) (fc : ℤ → ℕ → β) (fa fn fm fco fp : β)
    (fb : ℕ → β) (ff : Circuit → β) : Instr → β
  | .wire t => fw t
  | .const z b => fc z b
  | .add => fa
  | .neg => fn
  | .mul => fm
  | .comp => fco
  | .pair => fp
  | .bundle k => fb k
  | .flat F => ff F
theorem icode_pt : ComputableTidilyInPolyTime icode encInstr encICode :=
  ComputableTidilyInPolyTime.of_eq fun _ => rfl
theorem instr_wire_pt : ComputableTidilyInPolyTime Instr.wire (encList encUnary) encInstr :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encICode)
    (f := fun t : List ℕ => ((0, (t, ((0 : ℤ), ((0 : ℕ), cnil)))) : ICode)) (by fun_prop)
    (fun _ => rfl)
theorem instr_const_pt : ComputableTidilyInPolyTime (fun p : ℤ × ℕ => Instr.const p.1 p.2)
    (encPair encIntBin encUnary) encInstr :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encICode)
    (f := fun p : ℤ × ℕ => ((1, (([] : List ℕ), (p.1, (p.2, cnil)))) : ICode)) (by fun_prop)
    (fun _ => rfl)
theorem instr_bundle_pt : ComputableTidilyInPolyTime Instr.bundle encUnary encInstr :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encICode)
    (f := fun k : ℕ => ((7, (([] : List ℕ), ((0 : ℤ), (k, cnil)))) : ICode)) (by fun_prop)
    (fun _ => rfl)
theorem instr_flat_pt : ComputableTidilyInPolyTime Instr.flat encCirc encInstr :=
  ComputableTidilyInPolyTime.of_enc_eq (encB := encICode)
    (f := fun F : Circuit => ((8, (([] : List ℕ), ((0 : ℤ), ((0 : ℕ), F)))) : ICode)) (by fun_prop)
    (fun _ => rfl)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem Instr.wire_pt' {t : γ → List ℕ}
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => Instr.wire (t x)) encIn encInstr := instr_wire_pt.comp ht
@[fun_prop] theorem Instr.const_pt' {z : γ → ℤ} {b : γ → ℕ}
    (hz : ComputableTidilyInPolyTime z encIn encIntBin)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => Instr.const (z x) (b x)) encIn encInstr := by
  have h := instr_const_pt.comp (hz.prod hb)
  exact h
@[fun_prop] theorem Instr.bundle_pt' {k : γ → ℕ} (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => Instr.bundle (k x)) encIn encInstr :=
  instr_bundle_pt.comp hk
@[fun_prop] theorem Instr.flat_pt' {F : γ → Circuit} (hF : ComputableTidilyInPolyTime F encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => Instr.flat (F x)) encIn encInstr :=
  instr_flat_pt.comp hF
theorem Instr.elim_pt {β : Type} {encB : β ↪ List Bool} {i : γ → Instr}
    {fw : γ → List ℕ → β} {fc : γ → ℤ → ℕ → β} {fa fn fm fco fp : γ → β} {fb : γ → ℕ → β}
    {ff : γ → Circuit → β}
    (hi : ComputableTidilyInPolyTime i encIn encInstr)
    (hw : ComputableTidilyInPolyTime (fun p : γ × List ℕ => fw p.1 p.2)
      (encPair encIn (encList encUnary)) encB)
    (hc : ComputableTidilyInPolyTime (fun p : γ × (ℤ × ℕ) => fc p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encIntBin encUnary)) encB)
    (ha : ComputableTidilyInPolyTime fa encIn encB) (hn : ComputableTidilyInPolyTime fn encIn encB)
    (hm : ComputableTidilyInPolyTime fm encIn encB)
    (hco : ComputableTidilyInPolyTime fco encIn encB) (hp : ComputableTidilyInPolyTime fp encIn encB)
    (hb : ComputableTidilyInPolyTime (fun p : γ × ℕ => fb p.1 p.2) (encPair encIn encUnary) encB)
    (hf : ComputableTidilyInPolyTime (fun p : γ × Circuit => ff p.1 p.2) (encPair encIn encCirc) encB) :
    ComputableTidilyInPolyTime
      (fun x => (i x).elim (fw x) (fc x) (fa x) (fn x) (fm x) (fco x) (fp x) (fb x) (ff x))
      encIn encB := by
  have hcode : ComputableTidilyInPolyTime (fun x => icode (i x)) encIn encICode := icode_pt.comp hi
  have e : (fun x => (i x).elim (fw x) (fc x) (fa x) (fn x) (fm x) (fco x) (fp x) (fb x) (ff x)) =
      fun x =>
      if (icode (i x)).1 == 0 then fw x (icode (i x)).2.1
      else if (icode (i x)).1 == 1 then fc x (icode (i x)).2.2.1 (icode (i x)).2.2.2.1
      else if (icode (i x)).1 == 2 then fa x
      else if (icode (i x)).1 == 3 then fn x
      else if (icode (i x)).1 == 4 then fm x
      else if (icode (i x)).1 == 5 then fco x
      else if (icode (i x)).1 == 6 then fp x
      else if (icode (i x)).1 == 7 then fb x (icode (i x)).2.2.2.1
      else ff x (icode (i x)).2.2.2.2 := by
    funext x; cases i x <;> rfl
  rw [e]
  have ht : ComputableTidilyInPolyTime (fun x => (icode (i x)).1) encIn encUnary := by fun_prop
  have htab : ComputableTidilyInPolyTime (fun x => (icode (i x)).2.1) encIn (encList encUnary) := by
    fun_prop
  have hz : ComputableTidilyInPolyTime (fun x => (icode (i x)).2.2.1) encIn encIntBin := by fun_prop
  have hn' : ComputableTidilyInPolyTime (fun x => (icode (i x)).2.2.2.1) encIn encUnary := by fun_prop
  have hF : ComputableTidilyInPolyTime (fun x => (icode (i x)).2.2.2.2) encIn encCirc := by fun_prop
  have hq : ∀ m : ℕ, ComputableTidilyInPolyTime (fun x => (icode (i x)).1 == m) encIn encBool :=
    fun m => ComputableTidilyInPolyTime.unary_beq ht (ComputableTidilyInPolyTime.const _)
  have idp := @ComputableTidilyInPolyTime.id' γ encIn
  refine ComputableTidilyInPolyTime.cond (hq 0) (hw.comp (idp.prod htab)) ?_
  refine ComputableTidilyInPolyTime.cond (hq 1) (hc.comp (idp.prod (hz.prod hn'))) ?_
  refine ComputableTidilyInPolyTime.cond (hq 2) ha ?_
  refine ComputableTidilyInPolyTime.cond (hq 3) hn ?_
  refine ComputableTidilyInPolyTime.cond (hq 4) hm ?_
  refine ComputableTidilyInPolyTime.cond (hq 5) hco ?_
  refine ComputableTidilyInPolyTime.cond (hq 6) hp ?_
  exact ComputableTidilyInPolyTime.cond (hq 7) (hb.comp (idp.prod hn')) (hf.comp (idp.prod hF))
end
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
theorem len_encBool (b : Bool) : (encBool b).length = 1 := rfl
theorem len_encWire (w : Wire) :
    (encWire w).length = 10 + 2 * (wcode w).2.1 + (encIntBin (wcode w).2.2).length := by
  simp only [encWire_apply, encPair_apply, List.length_append, length_frame, len_encBool,
    encUnary_apply, List.length_replicate]
  omega
theorem len_encGate (g : RingGate) :
    (encGate g).length = 10 + 2 * (encWire (gcode g).2.1).length + (encWire (gcode g).2.2).length := by
  simp only [encGate_apply, encPair_apply, List.length_append, length_frame, len_encBool]
  omega
theorem len_encCirc (c : Circuit) :
    (encCirc c).length = 2 * (encList encGate c.gates).length + 1 +
      (encList encWire c.outputs).length := by
  simp only [encCirc_apply, encPair_apply, List.length_append, length_frame]
theorem len_encList_cons {α : Type} (e : α ↪ List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  simp only [encList_cons, List.length_append, length_frame]
theorem len_encList_append {α : Type} (e : α ↪ List Bool) (l m : List α) :
    (encList e (l ++ m)).length = (encList e l).length + (encList e m).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, len_encList_cons, ih]; omega
theorem length_le_len_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [len_encList_cons]; simp; omega
theorem len_le_len_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}
    (h : a ∈ l) : (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [len_encList_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega
theorem len_encList_map_le {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (f : α → β)
    (l : List α) (d : ℕ) (h : ∀ a ∈ l, (eb (f a)).length ≤ (ea a).length + d) :
    (encList eb (l.map f)).length ≤ (encList ea l).length + 2 * d * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, len_encList_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.mul_add]
    omega
theorem len_encList_sum {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum :=
  length_encList e l
theorem len_encList_le_of_prefix {α : Type} (e : α ↪ List Bool) {l m : List α} (h : l <+: m) :
    (encList e l).length ≤ (encList e m).length := by
  obtain ⟨t, rfl⟩ := h
  rw [len_encList_append]; omega
def wsubI (off : ℕ) (w : Wire) : Wire := w.elim Wire.input Wire.integer (fun k => .gate (k + off))
def gsubI (off : ℕ) (g : RingGate) : RingGate :=
  g.elim (fun a b => .add (wsubI off a) (wsubI off b)) (fun a b => .sub (wsubI off a) (wsubI off b))
    (fun a b => .mul (wsubI off a) (wsubI off b))
theorem wsubI_eq (off : ℕ) (w : Wire) : Wire.subst Wire.input off w = wsubI off w := by
  cases w <;> rfl
theorem gsubI_eq (off : ℕ) (g : RingGate) : RingGate.subst Wire.input off g = gsubI off g := by
  cases g <;> simp [RingGate.subst, gsubI, RingGate.elim, wsubI_eq]
theorem len_wsubI (off : ℕ) (w : Wire) : (encWire (wsubI off w)).length ≤ (encWire w).length + 2 * off := by
  rw [len_encWire, len_encWire]
  cases w <;> simp [wsubI, Wire.elim, wcode] <;> omega
theorem len_gsubI (off : ℕ) (g : RingGate) :
    (encGate (gsubI off g)).length ≤ (encGate g).length + 6 * off := by
  rw [len_encGate, len_encGate]
  cases g with
  | add a b => have := len_wsubI off a; have := len_wsubI off b; simp [gsubI, RingGate.elim, gcode]; omega
  | sub a b => have := len_wsubI off a; have := len_wsubI off b; simp [gsubI, RingGate.elim, gcode]; omega
  | mul a b => have := len_wsubI off a; have := len_wsubI off b; simp [gsubI, RingGate.elim, gcode]; omega
theorem cpair_eq (A B : Circuit) : cpair A B =
    ⟨A.gates ++ B.gates.map (gsubI A.gates.length), A.outputs ++ B.outputs.map (wsubI A.gates.length)⟩ := by
  have e1 : RingGate.subst Wire.input A.gates.length = gsubI A.gates.length :=
    funext (gsubI_eq _)
  have e2 : Wire.subst Wire.input A.gates.length = wsubI A.gates.length := funext (wsubI_eq _)
  simp only [cpair, e1, e2]
theorem gates_length_le (c : Circuit) : c.gates.length ≤ (encCirc c).length := by
  have := length_le_len_encList encGate c.gates; rw [len_encCirc]; omega
theorem outputs_length_le (c : Circuit) : c.outputs.length ≤ (encCirc c).length := by
  have := length_le_len_encList encWire c.outputs; rw [len_encCirc]; omega
theorem len_cpair (A B : Circuit) :
    (encCirc (cpair A B)).length ≤ (encCirc A).length + (encCirc B).length * (1 + 12 * A.gates.length) := by
  rw [cpair_eq]
  have hG := len_encList_map_le encGate encGate (gsubI A.gates.length) B.gates (6 * A.gates.length)
    (fun g _ => len_gsubI _ g)
  have hO := len_encList_map_le encWire encWire (wsubI A.gates.length) B.outputs (2 * A.gates.length)
    (fun w _ => len_wsubI _ w)
  have hg := length_le_len_encList encGate B.gates
  have ho := length_le_len_encList encWire B.outputs
  rw [len_encCirc, len_encCirc A, len_encCirc B]
  simp only [len_encList_append]
  set off := A.gates.length
  set gB := (encList encGate B.gates).length
  set oB := (encList encWire B.outputs).length
  have k1 : 2 * (6 * off) * B.gates.length ≤ 12 * off * gB := by
    have := Nat.mul_le_mul_left (12 * off) hg; nlinarith
  have k2 : 2 * (2 * off) * B.outputs.length ≤ 4 * off * oB := by
    have := Nat.mul_le_mul_left (4 * off) ho; nlinarith
  nlinarith
theorem foldl_cpair_gates_length (l : List Circuit) (acc : Circuit) :
    (l.foldl cpair acc).gates.length = acc.gates.length + (l.map fun c => c.gates.length).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons, ih, cpair_gates_length, List.map_cons,
      List.sum_cons]; omega
theorem sum_gates_le (l : List Circuit) :
    (l.map fun c => c.gates.length).sum ≤ (encList encCirc l).length := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.sum_cons, len_encList_cons]; have := gates_length_le c; omega
theorem sum_len_le (l : List Circuit) :
    (l.map fun c => (encCirc c).length).sum ≤ (encList encCirc l).length :=
  sum_length_le_length_encList encCirc l
theorem len_foldl_cpair (l : List Circuit) (acc : Circuit) (T : ℕ)
    (hT : acc.gates.length + (l.map fun c => c.gates.length).sum ≤ T) :
    (encCirc (l.foldl cpair acc)).length ≤
      (encCirc acc).length + (l.map fun c => (encCirc c).length).sum * (1 + 12 * T) := by
  induction l generalizing acc with
  | nil => simp
  | cons B l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hT ⊢
    have h1 := ih (cpair acc B) (by rw [cpair_gates_length]; omega)
    have h2 := len_cpair acc B
    have h3 : (encCirc B).length * (1 + 12 * acc.gates.length) ≤ (encCirc B).length * (1 + 12 * T) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
theorem len_cbundle (l : List Circuit) :
    (encCirc (cbundle l)).length ≤ 1 + (encList encCirc l).length * (1 + 12 * (encList encCirc l).length) := by
  have h := len_foldl_cpair l cnil (encList encCirc l).length (by simpa [cnil] using sum_gates_le l)
  have h2 := sum_len_le l
  have hc : (encCirc cnil).length = 1 := by simp [len_encCirc, cnil]
  unfold cbundle
  rw [hc] at h
  have := Nat.mul_le_mul_right (1 + 12 * (encList encCirc l).length) h2
  omega
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
section general
variable {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
@[fun_prop] theorem listGetD_pt' {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableTidilyInPolyTime l encIn (encList encA))
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) d) encIn encA := by
  have h := (ComputableTidilyInPolyTime.listGetD (encA := encA) (encL := encList encA) d).comp
    (hl.prod hi)
  exact h
@[fun_prop] theorem length_pt' {l : γ → List α}
    (hl : ComputableTidilyInPolyTime l encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableTidilyInPolyTime.length_list encA).comp hl
end general
abbrev encSP : List Wire × ℕ ↪ List Bool := encPair (encList encWire) encUnary
def wsubO (P : List Wire × ℕ) (w : Wire) : Wire :=
  w.elim (fun i => P.1.getD i (.integer 0)) Wire.integer (fun k => .gate (k + P.2))
def gsubO (P : List Wire × ℕ) (g : RingGate) : RingGate :=
  g.elim (fun a b => .add (wsubO P a) (wsubO P b)) (fun a b => .sub (wsubO P a) (wsubO P b))
    (fun a b => .mul (wsubO P a) (wsubO P b))
theorem wsubO_eq (A : Circuit) (w : Wire) :
    Wire.subst (outSubst A) A.gates.length w = wsubO (A.outputs, A.gates.length) w := by
  cases w <;> rfl
theorem gsubO_eq (A : Circuit) (g : RingGate) :
    RingGate.subst (outSubst A) A.gates.length g = gsubO (A.outputs, A.gates.length) g := by
  cases g <;> simp [RingGate.subst, gsubO, RingGate.elim, wsubO_eq]
theorem wsubO_pt : ComputableTidilyInPolyTime (fun p : (List Wire × ℕ) × Wire => wsubO p.1 p.2)
    (encPair encSP encWire) encWire := by
  unfold wsubO
  exact Wire.elim_pt (w := fun p : (List Wire × ℕ) × Wire => p.2)
    (fi := fun p i => p.1.1.getD i (.integer 0)) (fz := fun _ => Wire.integer)
    (fg := fun p k => .gate (k + p.1.2)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
theorem wsubI_pt : ComputableTidilyInPolyTime (fun p : ℕ × Wire => wsubI p.1 p.2)
    (encPair encUnary encWire) encWire := by
  unfold wsubI
  exact Wire.elim_pt (w := fun p : ℕ × Wire => p.2)
    (fi := fun _ => Wire.input) (fz := fun _ => Wire.integer)
    (fg := fun p k => .gate (k + p.1)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem wsubO_pt' {P : γ → List Wire × ℕ} {w : γ → Wire}
    (hP : ComputableTidilyInPolyTime P encIn encSP) (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => wsubO (P x) (w x)) encIn encWire := by
  have h := wsubO_pt.comp (hP.prod hw)
  exact h
@[fun_prop] theorem wsubI_pt' {o : γ → ℕ} {w : γ → Wire}
    (ho : ComputableTidilyInPolyTime o encIn encUnary) (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => wsubI (o x) (w x)) encIn encWire := by
  have h := wsubI_pt.comp (ho.prod hw)
  exact h
end
theorem gsubO_pt : ComputableTidilyInPolyTime (fun p : (List Wire × ℕ) × RingGate => gsubO p.1 p.2)
    (encPair encSP encGate) encGate := by
  unfold gsubO
  exact RingGate.elim_pt (encIn := encPair encSP encGate) (g := fun p : (List Wire × ℕ) × RingGate => p.2)
    (fa := fun p a b => RingGate.add (wsubO p.1 a) (wsubO p.1 b))
    (fs := fun p a b => RingGate.sub (wsubO p.1 a) (wsubO p.1 b))
    (fm := fun p a b => RingGate.mul (wsubO p.1 a) (wsubO p.1 b)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
theorem gsubI_pt : ComputableTidilyInPolyTime (fun p : ℕ × RingGate => gsubI p.1 p.2)
    (encPair encUnary encGate) encGate := by
  unfold gsubI
  exact RingGate.elim_pt (encIn := encPair encUnary encGate) (g := fun p : ℕ × RingGate => p.2)
    (fa := fun p a b => RingGate.add (wsubI p.1 a) (wsubI p.1 b))
    (fs := fun p a b => RingGate.sub (wsubI p.1 a) (wsubI p.1 b))
    (fm := fun p a b => RingGate.mul (wsubI p.1 a) (wsubI p.1 b)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
theorem ccomp_eq (A B : Circuit) : ccomp A B =
    ⟨A.gates ++ B.gates.map (fun g => gsubO (A.outputs, A.gates.length) g),
     B.outputs.map (fun w => wsubO (A.outputs, A.gates.length) w)⟩ := by
  have e1 : RingGate.subst (outSubst A) A.gates.length = gsubO (A.outputs, A.gates.length) :=
    funext (gsubO_eq A)
  have e2 : Wire.subst (outSubst A) A.gates.length = wsubO (A.outputs, A.gates.length) :=
    funext (wsubO_eq A)
  simp only [ccomp, e1, e2]
theorem ccomp_pt : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => ccomp p.1 p.2)
    (encPair encCirc encCirc) encCirc := by
  have e : (fun p : Circuit × Circuit => ccomp p.1 p.2) = fun p =>
      Circuit.mk (p.1.gates ++ p.2.gates.map (fun g => gsubO (p.1.outputs, p.1.gates.length) g))
        (p.2.outputs.map (fun w => wsubO (p.1.outputs, p.1.gates.length) w)) := by
    funext p; exact ccomp_eq p.1 p.2
  rw [e]
  have hP : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => (p.1.outputs, p.1.gates.length))
      (encPair encCirc encCirc) encSP := by fun_prop
  have hg := ComputableTidilyInPolyTime.mapWith gsubO_pt hP
    (show ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.2.gates) _ (encList encGate)
      by fun_prop)
  have ho := ComputableTidilyInPolyTime.mapWith wsubO_pt hP
    (show ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.2.outputs) _ (encList encWire)
      by fun_prop)
  have hga : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.1.gates)
      (encPair encCirc encCirc) (encList encGate) := by fun_prop
  exact Circuit.mk_pt' (ComputableTidilyInPolyTime.listAppend' hga hg) ho
theorem cpair_pt : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => cpair p.1 p.2)
    (encPair encCirc encCirc) encCirc := by
  have e : (fun p : Circuit × Circuit => cpair p.1 p.2) = fun p =>
      Circuit.mk (p.1.gates ++ p.2.gates.map (fun g => gsubI p.1.gates.length g))
        (p.1.outputs ++ p.2.outputs.map (fun w => wsubI p.1.gates.length w)) := by
    funext p; exact cpair_eq p.1 p.2
  rw [e]
  have hP : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.1.gates.length)
      (encPair encCirc encCirc) encUnary := by fun_prop
  have hg := ComputableTidilyInPolyTime.mapWith gsubI_pt hP
    (show ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.2.gates) _ (encList encGate)
      by fun_prop)
  have ho := ComputableTidilyInPolyTime.mapWith wsubI_pt hP
    (show ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.2.outputs) _ (encList encWire)
      by fun_prop)
  have hga : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.1.gates)
      (encPair encCirc encCirc) (encList encGate) := by fun_prop
  have hoa : ComputableTidilyInPolyTime (fun p : Circuit × Circuit => p.1.outputs)
      (encPair encCirc encCirc) (encList encWire) := by fun_prop
  exact Circuit.mk_pt' (ComputableTidilyInPolyTime.listAppend' hga hg)
    (ComputableTidilyInPolyTime.listAppend' hoa ho)
abbrev encStack : List Circuit ↪ List Bool := encList encCirc
theorem cnil_pt {γ : Type} {encIn : γ ↪ List Bool} :
    ComputableTidilyInPolyTime (fun _ : γ => cnil) encIn encCirc := ComputableTidilyInPolyTime.const _
theorem cbundle_pt : ComputableTidilyInPolyTime cbundle encStack encCirc := by
  have h := (ComputableTidilyInPolyTime.foldl_spec (list := fun l : List Circuit => l)
    (init := fun _ => cnil) (step := cpair) (encA := encCirc) (encB := encCirc)
    (encL := encList encCirc) ComputableTidilyInPolyTime.id' cnil_pt cpair_pt
    (fun l consumed state => state = consumed.foldl cpair cnil) (fun _ => rfl)
    (fun l consumed state value _ h => by rw [h, List.foldl_append]; rfl)
    (size := fun l => 1 + (encList encCirc l).length * (1 + 12 * (encList encCirc l).length))
    ((PolyBounded.const 1).add (PolyBounded.self.mul ((PolyBounded.const 1).add
      ((PolyBounded.const 12).mul PolyBounded.self))))
    (fun l consumed state hpre hs => by
      subst hs
      have h1 := len_cbundle consumed
      have h2 := len_encList_le_of_prefix encCirc hpre
      unfold cbundle at h1
      calc _ ≤ _ := h1
        _ ≤ _ := by gcongr)).1
  exact h
@[fun_prop] theorem cbundle_pt' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List Circuit}
    (hl : ComputableTidilyInPolyTime l encIn encStack) :
    ComputableTidilyInPolyTime (fun x => cbundle (l x)) encIn encCirc := cbundle_pt.comp hl
@[fun_prop] theorem ccomp_pt' {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → Circuit}
    (hA : ComputableTidilyInPolyTime A encIn encCirc) (hB : ComputableTidilyInPolyTime B encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => ccomp (A x) (B x)) encIn encCirc := by
  have h := ccomp_pt.comp (hA.prod hB)
  exact h
@[fun_prop] theorem cpair_pt' {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → Circuit}
    (hA : ComputableTidilyInPolyTime A encIn encCirc) (hB : ComputableTidilyInPolyTime B encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => cpair (A x) (B x)) encIn encCirc := by
  have h := cpair_pt.comp (hA.prod hB)
  exact h
@[fun_prop] theorem cwire_pt' {γ : Type} {encIn : γ ↪ List Bool} {t : γ → List ℕ}
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => cwire (t x)) encIn encCirc := by
  unfold cwire
  have : ComputableTidilyInPolyTime (fun x => (t x).map Wire.input) encIn (encList encWire) :=
    (ComputableTidilyInPolyTime.map wire_input_pt).comp ht
  exact Circuit.mk_pt' (ComputableTidilyInPolyTime.const _) this
@[fun_prop] theorem cconst_pt' {γ : Type} {encIn : γ ↪ List Bool} {z : γ → ℤ} {b : γ → ℕ}
    (hz : ComputableTidilyInPolyTime z encIn encIntBin) (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => cconst (z x) (b x)) encIn encCirc := by
  unfold cconst
  exact Circuit.mk_pt' (ComputableTidilyInPolyTime.const _)
    (ComputableTidilyInPolyTime.replicate hb (Wire.integer_pt' hz))
def compS (s : List Circuit) : List Circuit :=
  if 2 ≤ s.length then ccomp (s.getD 1 cnil) (s.getD 0 cnil) :: s.drop 2 else s
def pairS (s : List Circuit) : List Circuit :=
  if 2 ≤ s.length then cpair (s.getD 1 cnil) (s.getD 0 cnil) :: s.drop 2 else s
theorem step_eq (s : List Circuit) (i : Instr) : step s i =
    i.elim (fun t => cwire t :: s) (fun z b => cconst z b :: s) (cadd :: s) (cneg :: s)
      (cmul :: s) (compS s) (pairS s) (fun k => cbundle (s.take k).reverse :: s.drop k)
      (fun F => F :: s) := by
  rcases s with _ | ⟨B, _ | ⟨A, s⟩⟩ <;> cases i <;> rfl
theorem compS_pt : ComputableTidilyInPolyTime compS encStack encStack := by
  unfold compS
  have hl : ComputableTidilyInPolyTime (fun s : List Circuit => s.length) encStack encUnary := by
    fun_prop
  refine ComputableTidilyInPolyTime.ite_decide (condition := fun s : List Circuit => 2 ≤ s.length)
    (ComputableTidilyInPolyTime.unary_le' (ComputableTidilyInPolyTime.const _) hl) ?_
    ComputableTidilyInPolyTime.id'
  exact ComputableTidilyInPolyTime.cons' (by fun_prop)
    (ComputableTidilyInPolyTime.listDropWithInput ComputableTidilyInPolyTime.id'
      (ComputableTidilyInPolyTime.const _))
theorem pairS_pt : ComputableTidilyInPolyTime pairS encStack encStack := by
  unfold pairS
  have hl : ComputableTidilyInPolyTime (fun s : List Circuit => s.length) encStack encUnary := by
    fun_prop
  refine ComputableTidilyInPolyTime.ite_decide (condition := fun s : List Circuit => 2 ≤ s.length)
    (ComputableTidilyInPolyTime.unary_le' (ComputableTidilyInPolyTime.const _) hl) ?_
    ComputableTidilyInPolyTime.id'
  exact ComputableTidilyInPolyTime.cons' (by fun_prop)
    (ComputableTidilyInPolyTime.listDropWithInput ComputableTidilyInPolyTime.id'
      (ComputableTidilyInPolyTime.const _))
theorem step_pt : ComputableTidilyInPolyTime (fun p : List Circuit × Instr => step p.1 p.2)
    (encPair encStack encInstr) encStack := by
  have e : (fun p : List Circuit × Instr => step p.1 p.2) = fun p =>
      p.2.elim (fun t => cwire t :: p.1) (fun z b => cconst z b :: p.1) (cadd :: p.1)
        (cneg :: p.1) (cmul :: p.1) (compS p.1) (pairS p.1)
        (fun k => cbundle (p.1.take k).reverse :: p.1.drop k) (fun F => F :: p.1) := by
    funext p; exact step_eq p.1 p.2
  rw [e]
  have hs : ComputableTidilyInPolyTime (fun p : List Circuit × Instr => p.1)
      (encPair encStack encInstr) encStack := by fun_prop
  apply Instr.elim_pt (by fun_prop)
  · exact ComputableTidilyInPolyTime.cons' (by fun_prop) (by fun_prop)
  · exact ComputableTidilyInPolyTime.cons' (by fun_prop) (by fun_prop)
  · exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const _) hs
  · exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const _) hs
  · exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const _) hs
  · exact compS_pt.comp hs
  · exact pairS_pt.comp hs
  · have hs2 : ComputableTidilyInPolyTime (fun p : (List Circuit × Instr) × ℕ => p.1.1)
        (encPair (encPair encStack encInstr) encUnary) encStack := by fun_prop
    have hk : ComputableTidilyInPolyTime (fun p : (List Circuit × Instr) × ℕ => p.2)
        (encPair (encPair encStack encInstr) encUnary) encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.cons'
      (cbundle_pt'
        (ComputableTidilyInPolyTime.listReverseWithInput
          (ComputableTidilyInPolyTime.listTakeWithInput hs2 hk)))
      (ComputableTidilyInPolyTime.listDropWithInput hs2 hk)
  · exact ComputableTidilyInPolyTime.cons' (by fun_prop) (by fun_prop)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
def gW (g : RingGate) : List Wire := g.elim (fun a b => [a, b]) (fun a b => [a, b]) (fun a b => [a, b])
def allW (c : Circuit) : List Wire := c.outputs ++ c.gates.flatMap gW
def WB (N n : ℕ) : Wire → Prop
  | .input i => i ≤ N
  | .integer z => (encIntBin z).length ≤ N + 1
  | .gate k => k ≤ n + N
def COK (N : ℕ) (c : Circuit) : Prop := ∀ w ∈ allW c, WB N c.gates.length w
theorem WB.mono {N n m : ℕ} {w : Wire} (h : WB N n w) (hnm : n ≤ m) : WB N m w := by
  cases w <;> simp only [WB] at h ⊢ <;> omega
def cm (c : Circuit) : ℕ := c.gates.length + c.outputs.length + 1
def SM (s : List Circuit) : ℕ := (s.map cm).sum
def wt : Instr → ℕ
  | .wire t => t.length + 1
  | .const _ b => b + 1
  | .add => 3
  | .neg => 3
  | .mul => 3
  | .comp => 0
  | .pair => 0
  | .bundle _ => 1
  | .flat F => cm F
def wsum (q : List Instr) : ℕ := (q.map wt).sum
theorem SM_append (s t : List Circuit) : SM (s ++ t) = SM s + SM t := by
  simp [SM]
theorem SM_cons (c : Circuit) (s : List Circuit) : SM (c :: s) = cm c + SM s := by
  simp [SM]
theorem SM_reverse (s : List Circuit) : SM s.reverse = SM s := by
  simp [SM, List.sum_reverse]
theorem sum_go_le (l : List Circuit) :
    (l.map fun c => c.gates.length).sum + (l.map fun c => c.outputs.length).sum ≤ SM l := by
  induction l with
  | nil => simp [SM]
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, SM_cons, cm]
    omega
theorem cm_cbundle (l : List Circuit) : cm (cbundle l) ≤ SM l + 1 := by
  have h3 : (cbundle l).gates.length = (l.map fun c => c.gates.length).sum := by
    unfold cbundle; rw [foldl_cpair_gates_length]; simp [cnil]
  have h2 := cbundle_outputs_length l
  have h4 := sum_go_le l
  unfold cm
  omega
theorem SM_step (s : List Circuit) (i : Instr) : SM (step s i) ≤ SM s + wt i := by
  cases i with
  | wire t => simp [step, SM_cons, cm, cwire, wt]; omega
  | const z b => simp [step, SM_cons, cm, cconst, wt]; omega
  | add => simp [step, SM_cons, cm, cadd, wt]; omega
  | neg => simp [step, SM_cons, cm, cneg, wt]; omega
  | mul => simp [step, SM_cons, cm, cmul, wt]; omega
  | comp =>
    rcases s with _ | ⟨B, _ | ⟨A, s⟩⟩
    · simp [step, wt]
    · simp [step, wt]
    · simp only [step, SM_cons, cm, ccomp_gates_length, ccomp_outputs_length, wt]; omega
  | pair =>
    rcases s with _ | ⟨B, _ | ⟨A, s⟩⟩
    · simp [step, wt]
    · simp [step, wt]
    · simp only [step, SM_cons, cm, cpair_gates_length, cpair_outputs_length, wt]; omega
  | bundle k =>
    simp only [step, SM_cons, wt]
    have h := cm_cbundle (s.take k).reverse
    rw [SM_reverse] at h
    have h2 := SM_append (s.take k) (s.drop k)
    rw [List.take_append_drop] at h2
    omega
  | flat F => simp [step, SM_cons, wt]; omega
theorem mem_allW_cpair {A B : Circuit} {w : Wire} (h : w ∈ allW (cpair A B)) :
    w ∈ allW A ∨ ∃ v ∈ allW B, w = wsubI A.gates.length v := by
  rw [cpair_eq] at h
  simp only [allW, List.mem_append, List.mem_map, List.flatMap_append, List.mem_flatMap] at h
  rcases h with (h | ⟨v, hv, rfl⟩) | (⟨g, hg, hw⟩ | ⟨g, ⟨g', hg', rfl⟩, hw⟩)
  · exact Or.inl (by simp [allW, h])
  · exact Or.inr ⟨v, by simp [allW, hv], rfl⟩
  · exact Or.inl (by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨g, hg, hw⟩)
  · right
    cases g' with
    | add a b =>
      simp [gsubI, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
    | sub a b =>
      simp [gsubI, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
    | mul a b =>
      simp [gsubI, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
theorem mem_allW_ccomp {A B : Circuit} {w : Wire} (h : w ∈ allW (ccomp A B)) :
    w ∈ allW A ∨ ∃ v ∈ allW B, w = wsubO (A.outputs, A.gates.length) v := by
  rw [ccomp_eq] at h
  simp only [allW, List.mem_append, List.mem_map, List.flatMap_append, List.mem_flatMap] at h
  rcases h with ⟨v, hv, rfl⟩ | (⟨g, hg, hw⟩ | ⟨g, ⟨g', hg', rfl⟩, hw⟩)
  · exact Or.inr ⟨v, by simp [allW, hv], rfl⟩
  · exact Or.inl (by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨g, hg, hw⟩)
  · right
    cases g' with
    | add a b =>
      simp [gsubO, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
    | sub a b =>
      simp [gsubO, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
    | mul a b =>
      simp [gsubO, RingGate.elim, gW] at hw
      rcases hw with rfl | rfl
      · exact ⟨a, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
      · exact ⟨b, by simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨_, hg', by simp [gW, RingGate.elim]⟩, rfl⟩
theorem COK_cpair {N : ℕ} {A B : Circuit} (hA : COK N A) (hB : COK N B) : COK N (cpair A B) := by
  intro w hw
  rw [cpair_gates_length]
  rcases mem_allW_cpair hw with h | ⟨v, hv, rfl⟩
  · exact (hA w h).mono (by omega)
  · have := hB v hv
    cases v <;> simp only [wsubI, Wire.elim, WB] at this ⊢ <;> omega
theorem COK_ccomp {N : ℕ} {A B : Circuit} (hA : COK N A) (hB : COK N B) : COK N (ccomp A B) := by
  intro w hw
  rw [ccomp_gates_length]
  rcases mem_allW_ccomp hw with h | ⟨v, hv, rfl⟩
  · exact (hA w h).mono (by omega)
  · have := hB v hv
    cases v with
    | input i =>
      simp only [wsubO, Wire.elim]
      rw [List.getD_eq_getElem?_getD]
      rcases ho : A.outputs[i]? with _ | o
      · simp [WB]
      · have hmem : o ∈ allW A := by simp [allW, List.mem_of_getElem? ho]
        exact (hA o hmem).mono (by omega)
    | integer z => simpa [wsubO, Wire.elim, WB] using this
    | gate k => simp only [wsubO, Wire.elim, WB] at this ⊢; omega
theorem COK_cnil (N : ℕ) : COK N cnil := by simp [COK, allW, cnil]
theorem COK_foldl_cpair {N : ℕ} (l : List Circuit) (hl : ∀ c ∈ l, COK N c) (acc : Circuit)
    (hacc : COK N acc) : COK N (l.foldl cpair acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons c l ih =>
    exact ih (fun d hd => hl d (by simp [hd])) _ (COK_cpair hacc (hl c (by simp)))
theorem COK_cbundle {N : ℕ} (l : List Circuit) (hl : ∀ c ∈ l, COK N c) : COK N (cbundle l) :=
  COK_foldl_cpair l hl cnil (COK_cnil N)
theorem len_wire_le_circ {c : Circuit} {w : Wire} (h : w ∈ allW c) :
    (encWire w).length ≤ (encCirc c).length := by
  rw [len_encCirc]
  simp only [allW, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨g, hg, hw⟩
  · have := len_le_len_encList_of_mem encWire h; omega
  · have h1 := len_le_len_encList_of_mem encGate hg
    have h2 : (encWire w).length ≤ (encGate g).length := by
      rw [len_encGate]
      cases g <;> simp [gW, RingGate.elim] at hw <;> rcases hw with rfl | rfl <;> simp [gcode] <;> omega
    omega
theorem COK_of_len {N : ℕ} {c : Circuit} (h : (encCirc c).length ≤ N) : COK N c := by
  intro w hw
  have h1 := len_wire_le_circ hw
  rw [len_encWire] at h1
  cases w <;> simp [WB, wcode] at h1 ⊢ <;> omega
theorem len_encInstr (i : Instr) : (encInstr i).length =
    2 * (icode i).1 + 1 + (2 * (encList encUnary (icode i).2.1).length + 1 +
      (2 * (encIntBin (icode i).2.2.1).length + 1 + (2 * (icode i).2.2.2.1 + 1 +
        (encCirc (icode i).2.2.2.2).length))) := by
  simp only [encInstr_apply, encPair_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate]
theorem wt_le (i : Instr) : wt i ≤ (encInstr i).length := by
  rw [len_encInstr]
  cases i with
  | wire t => have := length_le_len_encList encUnary t; simp [wt, icode]; omega
  | flat F =>
    have h1 := length_le_len_encList encGate F.gates
    have h2 := length_le_len_encList encWire F.outputs
    have h3 := len_encCirc F
    simp [wt, icode, cm]; omega
  | _ => simp [wt, icode] <;> omega
theorem wsum_le (q : List Instr) : wsum q ≤ (encProg q).length := by
  have h2 : wsum q ≤ (q.map fun a => (encInstr a).length).sum := by
    unfold wsum
    induction q with
    | nil => simp
    | cons a q ih => simp only [List.map_cons, List.sum_cons]; have := wt_le a; omega
  exact h2.trans (sum_length_le_length_encList encInstr q)
theorem wsum_prefix {q x : List Instr} (h : q <+: x) : wsum q ≤ wsum x := by
  obtain ⟨t, rfl⟩ := h
  simp [wsum]
theorem COK_step {N : ℕ} (s : List Circuit) (i : Instr) (hN : 1 ≤ N)
    (hi : (encInstr i).length ≤ N) (hs : ∀ c ∈ s, COK N c) : ∀ c ∈ step s i, COK N c := by
  have hcons : ∀ (c : Circuit) (s' : List Circuit), COK N c → (∀ d ∈ s', COK N d) →
      ∀ d ∈ c :: s', COK N d := by
    intro c s' hc hs' d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hs' d hd
  rw [len_encInstr] at hi
  cases i with
  | wire t =>
    refine hcons _ _ ?_ hs
    intro w hw
    simp only [allW, cwire, List.flatMap_nil, List.append_nil, List.mem_map] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have := len_le_len_encList_of_mem encUnary hj
    simp [icode] at hi this
    simp only [WB]; omega
  | const z b =>
    refine hcons _ _ ?_ hs
    intro w hw
    simp only [allW, cconst, List.flatMap_nil, List.append_nil, List.mem_replicate] at hw
    rw [hw.2]; simp [icode] at hi; simp only [WB]; simp; omega
  | add =>
    refine hcons _ _ ?_ hs
    intro w hw
    simp [allW, cadd, gW, RingGate.elim] at hw
    rcases hw with rfl | rfl | rfl <;> simp [WB] <;> omega
  | neg =>
    refine hcons _ _ ?_ hs
    intro w hw
    simp [allW, cneg, gW, RingGate.elim] at hw
    rcases hw with rfl | rfl | rfl <;> simp [WB] <;> omega
  | mul =>
    refine hcons _ _ ?_ hs
    intro w hw
    simp [allW, cmul, gW, RingGate.elim] at hw
    rcases hw with rfl | rfl | rfl <;> simp [WB] <;> omega
  | comp =>
    rcases s with _ | ⟨B, _ | ⟨A, s⟩⟩
    · exact hs
    · exact hs
    · exact hcons _ _ (COK_ccomp (hs A (by simp)) (hs B (by simp)))
        (fun d hd => hs d (by simp [hd]))
  | pair =>
    rcases s with _ | ⟨B, _ | ⟨A, s⟩⟩
    · exact hs
    · exact hs
    · exact hcons _ _ (COK_cpair (hs A (by simp)) (hs B (by simp)))
        (fun d hd => hs d (by simp [hd]))
  | bundle k =>
    exact hcons _ _ (COK_cbundle _ (fun c hc => hs c
      (List.mem_of_mem_take (List.mem_reverse.mp hc))))
      (fun d hd => hs d (List.mem_of_mem_drop hd))
  | flat F =>
    refine hcons _ _ (COK_of_len ?_) hs
    simp [icode] at hi; omega
theorem len_wire_WB {N n : ℕ} {w : Wire} (h : WB N n w) :
    (encWire w).length ≤ 2 * n + 2 * N + 11 := by
  rw [len_encWire]
  cases w <;> simp [WB, wcode] at h ⊢ <;> omega
theorem len_encList_le_mul {α : Type} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [len_encList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega
theorem len_circ_COK {N : ℕ} {c : Circuit} (h : COK N c) (hn : c.gates.length ≤ N) :
    (encCirc c).length ≤ cm c * (174 + 48 * N) := by
  have hw : ∀ w ∈ allW c, (encWire w).length ≤ 4 * N + 11 := fun w hw => by
    have := len_wire_WB (h w hw); omega
  have hg : ∀ g ∈ c.gates, (encGate g).length ≤ 10 + 3 * (4 * N + 11) := by
    intro g hg
    rw [len_encGate]
    have hm : ∀ v ∈ gW g, v ∈ allW c := fun v hv => by
      simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨g, hg, hv⟩
    cases g with
    | add a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp [gcode]; omega
    | sub a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp [gcode]; omega
    | mul a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp [gcode]; omega
  have hG := len_encList_le_mul encGate c.gates _ hg
  have hO := len_encList_le_mul encWire c.outputs _ (fun w hw' => hw w (by simp [allW, hw']))
  rw [len_encCirc]
  unfold cm
  nlinarith
theorem len_stack {N : ℕ} {s : List Circuit} (h : ∀ c ∈ s, COK N c) (hS : SM s ≤ N) :
    (encStack s).length ≤ N * (349 + 96 * N) := by
  have key : (encStack s).length ≤ SM s * (349 + 96 * N) := by
    have hall : ∀ c ∈ s, c.gates.length ≤ N := by
      intro c hc
      have : cm c ≤ SM s := by
        unfold SM; exact List.le_sum_of_mem (List.mem_map_of_mem hc)
      unfold cm at this; omega
    clear hS
    induction s with
    | nil => simp [SM]
    | cons c s ih =>
      rw [len_encList_cons, SM_cons]
      have h1 := len_circ_COK (h c (by simp)) (hall c (by simp))
      have h2 := ih (fun d hd => h d (by simp [hd])) (fun d hd => hall d (by simp [hd]))
      have h3 : 1 ≤ cm c := by unfold cm; omega
      nlinarith
  exact key.trans (Nat.mul_le_mul_right _ hS)
theorem run_pt : ComputableTidilyInPolyTime (fun p : List Instr => p.foldl step [])
    encProg encStack := by
  refine (ComputableTidilyInPolyTime.foldl_spec (list := fun p : List Instr => p)
    (init := fun _ => []) (step := step) (encA := encInstr) (encB := encStack)
    (encL := encProg) ComputableTidilyInPolyTime.id' (ComputableTidilyInPolyTime.const _) step_pt
    (fun x consumed state => (∀ c ∈ state, COK (encProg x).length c) ∧ SM state ≤ wsum consumed)
    (fun _ => ⟨by simp, by simp [SM]⟩) ?_
    (size := fun x => (encProg x).length * (349 + 96 * (encProg x).length))
    (PolyBounded.self.mul ((PolyBounded.const 349).add ((PolyBounded.const 96).mul PolyBounded.self)))
    ?_).1
  · intro x consumed state value hpre ⟨hc, hS⟩
    have hmem : value ∈ x := hpre.subset (by simp)
    have hlen := len_le_len_encList_of_mem encInstr hmem
    have hN : 1 ≤ (encProg x).length := by
      have : 1 ≤ (encInstr value).length := by rw [len_encInstr]; omega
      show 1 ≤ (encList encInstr x).length
      omega
    refine ⟨COK_step state value hN hlen hc, ?_⟩
    have h1 := SM_step state value
    have h2 : wsum (consumed ++ [value]) = wsum consumed + wt value := by simp [wsum]
    omega
  · intro x consumed state hpre ⟨hc, hS⟩
    exact len_stack hc (hS.trans ((wsum_prefix hpre).trans (wsum_le x)))
theorem flatten_pt : ComputableTidilyInPolyTime flatten encProg encCirc := by
  have e : flatten = fun p => (p.foldl step []).headD cnil := by
    funext p; rfl
  rw [e]
  exact (ComputableTidilyInPolyTime.headD (encA := encCirc) (encL := encList encCirc) cnil).comp run_pt
theorem flatten_poly : ComputableInPolyTime flatten encProg encCirc :=
  ComputableInPolyTime.of_tidy flatten_pt
@[fun_prop] theorem flatten_pt' {γ : Type} {encIn : γ ↪ List Bool} {p : γ → List Instr}
    (hp : ComputableTidilyInPolyTime p encIn encProg) :
    ComputableTidilyInPolyTime (fun x => flatten (p x)) encIn encCirc := flatten_pt.comp hp
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
theorem digits_two_eq_bits (n : ℕ) : (Nat.digits 2 n).map (fun i => i == 1) = n.bits := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by norm_num) hn, List.map_cons]
      have hb : n.bits = n.bodd :: (n / 2).bits := by
        have key : (Nat.bit n.bodd (Nat.div2 n)).bits = n.bodd :: (Nat.div2 n).bits := by
          apply Nat.bits_append_bit
          intro h0
          have := Nat.bodd_add_div2 n
          rw [h0] at this
          cases hbd : n.bodd
          · rw [hbd] at this; simp at this; omega
          · rfl
        rw [Nat.bit_bodd_div2, Nat.div2_val] at key
        exact key
      rw [hb, ih (n / 2) (Nat.div_lt_self hn (by norm_num))]
      congr 1
      rw [Nat.mod_two_of_bodd]; cases n.bodd <;> rfl
theorem natWord_eq (n : ℕ) : natWord n = List.replicate n.bits.length true ++ [false] ++ n.bits := by
  simp only [natWord, digits_two_eq_bits]
theorem natWordB_pt : ComputableTidilyInPolyTime natWord encNat encBits := by
  have e : natWord = fun n => List.replicate n.bits.length true ++ [false] ++ n.bits := by
    funext n; exact natWord_eq n
  rw [e]
  have hb : ComputableTidilyInPolyTime (fun n : ℕ => n.bits) encNat encBits :=
    ComputableTidilyInPolyTime.natBits
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
    ComputableTidilyInPolyTime.length_bits_comp hb
  have hr : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n.bits.length true) encNat encBits :=
    (ComputableTidilyInPolyTime.bitsReplicate true).comp hl
  exact ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend hr (ComputableTidilyInPolyTime.const _)) hb
theorem natWord_pt : ComputableTidilyInPolyTime natWord encUnary encBits :=
  natWordB_pt.comp ComputableTidilyInPolyTime.unary_to_binary
theorem intWord_pt : ComputableTidilyInPolyTime intWord encIntBin encBits := by
  have hraw : ComputableTidilyInPolyTime (fun z : ℤ => encIntBin z) encIntBin encBits :=
    ComputableTidilyInPolyTime.encode encIntBin
  have habs : ComputableTidilyInPolyTime (fun z : ℤ => z.natAbs) encIntBin encNat :=
    ComputableTidilyInPolyTime.of_enc_eq (ComputableTidilyInPolyTime.bitsTail.comp hraw)
      (fun z => by simp)
  have hsgn : ComputableTidilyInPolyTime (fun z : ℤ => decide (z < 0)) encIntBin encBool :=
    ComputableTidilyInPolyTime.of_enc_eq
      ((ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hraw)
      (fun z => by simp [encBool])
  have e : intWord = fun z => decide (z < 0) :: natWord z.natAbs := by
    funext z; rfl
  rw [e]
  exact ComputableTidilyInPolyTime.bitsCons hsgn (natWordB_pt.comp habs)
theorem Wire.word_eq (w : Wire) : w.word =
    w.elim (fun i => [false, false] ++ natWord i) (fun z => [false, true] ++ intWord z)
      (fun k => [true, false] ++ natWord k) := by
  cases w <;> rfl
theorem wire_word_pt : ComputableTidilyInPolyTime Wire.word encWire encBits := by
  have e : Wire.word = fun w => w.elim (fun i => [false, false] ++ natWord i)
      (fun z => [false, true] ++ intWord z) (fun k => [true, false] ++ natWord k) := by
    funext w; exact Wire.word_eq w
  rw [e]
  exact Wire.elim_pt (w := fun w => w) (fi := fun _ i => [false, false] ++ natWord i)
    (fz := fun _ z => [false, true] ++ intWord z) (fg := fun _ k => [true, false] ++ natWord k)
    ComputableTidilyInPolyTime.id'
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.const _)
      (natWord_pt.comp (ComputableTidilyInPolyTime.snd _ _)))
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.const _)
      (intWord_pt.comp (ComputableTidilyInPolyTime.snd _ _)))
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.const _)
      (natWord_pt.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem gate_word_pt : ComputableTidilyInPolyTime RingGate.word encGate encBits := by
  have e : RingGate.word = fun g => g.elim (fun a b => [false, false] ++ a.word ++ b.word)
      (fun a b => [false, true] ++ a.word ++ b.word) (fun a b => [true, false] ++ a.word ++ b.word) := by
    funext g; cases g <;> rfl
  rw [e]
  have h : ∀ tag : List Bool, ComputableTidilyInPolyTime
      (fun p : RingGate × (Wire × Wire) => tag ++ p.2.1.word ++ p.2.2.word)
      (encPair encGate (encPair encWire encWire)) encBits := fun tag =>
    ComputableTidilyInPolyTime.bitsAppend
      (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.const _)
        (wire_word_pt.comp (by fun_prop)))
      (wire_word_pt.comp (by fun_prop))
  exact RingGate.elim_pt (g := fun g => g) ComputableTidilyInPolyTime.id' (h _) (h _) (h _)
theorem word_pt : ComputableTidilyInPolyTime Circuit.word encCirc encBits := by
  have e : Circuit.word = fun c => natWord c.gates.length ++ c.gates.flatMap RingGate.word ++
      natWord c.outputs.length ++ c.outputs.flatMap Wire.word := by
    funext c; rfl
  rw [e]
  have hg : ComputableTidilyInPolyTime (fun c : Circuit => c.gates) encCirc (encList encGate) := by
    fun_prop
  have ho : ComputableTidilyInPolyTime (fun c : Circuit => c.outputs) encCirc (encList encWire) := by
    fun_prop
  have h1 := natWord_pt.comp (ComputableTidilyInPolyTime.length_list encGate |>.comp hg)
  have h2 := ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ g => RingGate.word g) hg
    (gate_word_pt.comp (ComputableTidilyInPolyTime.snd _ _))
  have h3 := natWord_pt.comp (ComputableTidilyInPolyTime.length_list encWire |>.comp ho)
  have h4 := ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ w => Wire.word w) ho
    (wire_word_pt.comp (ComputableTidilyInPolyTime.snd _ _))
  exact ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend h1 h2) h3) h4
theorem word_poly : ComputableInPolyTime Circuit.word encCirc encBits :=
  ComputableInPolyTime.of_tidy word_pt
@[fun_prop] theorem word_pt' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → Circuit}
    (hc : ComputableTidilyInPolyTime c encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => (c x).word) encIn encBits := word_pt.comp hc
theorem generator_pt {gen : ℕ → List Instr} (h : ComputableTidilyInPolyTime gen encUnary encProg) :
    ComputableTidilyInPolyTime (fun x : List Bool => (flatten (gen x.length)).word) encBits encBits :=
  word_pt.comp (flatten_pt.comp (h.comp ComputableTidilyInPolyTime.length_bits))
theorem generator_poly {gen : ℕ → List Instr} (h : ComputableInPolyTime gen encUnary encProg) :
    ComputableInPolyTime (fun x : List Bool => (flatten (gen x.length)).word)
      (Function.Embedding.refl _) (Function.Embedding.refl _) :=
  ComputableInPolyTime.of_tidy (generator_pt h.tidy)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem instr_const_pt' (i : Instr) : ComputableTidilyInPolyTime (fun _ : γ => i) encIn encInstr :=
  ComputableTidilyInPolyTime.const _
theorem prog_singleton_pt' {i : γ → Instr}
    (hi : ComputableTidilyInPolyTime i encIn encInstr) :
    ComputableTidilyInPolyTime (fun x => [i x]) encIn encProg :=
  ComputableTidilyInPolyTime.cons' hi (ComputableTidilyInPolyTime.const _)
theorem unary_div_pt : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
    (encPair encUnary encUnary) encUnary := by
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) (encPair encUnary encUnary) encNat :=
    (ComputableInPolyTime.binary_div.tidy).comp
      ((ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.fst _ _)).prod
        (ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)))
  have hm := (ComputableInPolyTime.binary_min_unary.tidy).comp
    ((ComputableTidilyInPolyTime.fst encUnary encUnary).prod hb)
  refine ComputableTidilyInPolyTime.of_enc_eq hm (fun p => ?_)
  simp only [Function.comp_apply]
  rw [Nat.min_eq_right (Nat.div_le_self _ _)]
theorem unary_mod_pt : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
    (encPair encUnary encUnary) encUnary := by
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 % p.2) (encPair encUnary encUnary) encNat :=
    (ComputableInPolyTime.binary_mod.tidy).comp
      ((ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.fst _ _)).prod
        (ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)))
  have hm := (ComputableInPolyTime.binary_min_unary.tidy).comp
    ((ComputableTidilyInPolyTime.fst encUnary encUnary).prod hb)
  refine ComputableTidilyInPolyTime.of_enc_eq hm (fun p => ?_)
  simp only [Function.comp_apply]
  rw [Nat.min_eq_right (Nat.mod_le _ _)]
@[fun_prop] theorem unary_div_pt' {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x / b x) encIn encUnary := by
  have h := unary_div_pt.comp (ha.prod hb)
  exact h
@[fun_prop] theorem unary_mod_pt' {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x % b x) encIn encUnary := by
  have h := unary_mod_pt.comp (ha.prod hb)
  exact h
theorem intCast_unary_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => ((n x : ℕ) : ℤ)) encIn encIntBin := by
  have hw : ComputableTidilyInPolyTime (fun x => false :: (n x).bits) encIn encBits :=
    ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const _)
      (ComputableTidilyInPolyTime.natBits.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hn))
  exact ComputableTidilyInPolyTime.of_enc_eq hw (fun x => by simp)
end
def sumProg (k : ℕ) : List Instr :=
  [.const 0 1] ++ (List.range k).flatMap (fun i => [.wire [i], .pair, .add, .comp])
theorem sumProg_pt : ComputableTidilyInPolyTime sumProg encUnary encProg := by
  have e : sumProg = fun k =>
      [Instr.const 0 1] ++ (List.range k).flatMap (fun i => [Instr.wire [i], .pair, .add, .comp]) := rfl
  rw [e]
  fun_prop
def tableProg (p : ℕ × ℕ × ℕ) : List Instr :=
  [.wire ((List.range p.1).map fun k => (k % p.2.1) * p.2.2 + k / p.2.1), .bundle 1]
theorem tableProg_pt : ComputableTidilyInPolyTime tableProg
    (encPair encUnary (encPair encUnary encUnary)) encProg := by
  have e : tableProg = fun p =>
      [Instr.wire ((List.range p.1).map fun k => (k % p.2.1) * p.2.2 + k / p.2.1), .bundle 1] := rfl
  rw [e]
  have ht : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ => (List.range p.1).map fun k => (k % p.2.1) * p.2.2 + k / p.2.1)
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) :=
    ComputableTidilyInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
  fun_prop
theorem sumProg_word_poly :
    ComputableInPolyTime (fun x : List Bool => (flatten (sumProg x.length)).word)
      (Function.Embedding.refl _) (Function.Embedding.refl _) :=
  generator_poly (ComputableInPolyTime.of_tidy sumProg_pt)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
theorem val_sub_eq {M : ℕ} [NeZero M] (a b : ZMod M) : (a - b).val = (a.val + (M - b.val)) % M := by
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
  split_ifs with h
  · subst h; simp [Nat.add_mod_right]
  · rfl
theorem val_neg_eq {M : ℕ} [NeZero M] (a : ZMod M) : (-a).val = (M - a.val) % M := by
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have h1 : a.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have h2 : a.val < M := ZMod.val_lt a
    rw [Nat.mod_eq_of_lt (by omega)]
theorem val_nsmul_eq {M : ℕ} [NeZero M] (k : ℕ) (a : ZMod M) : (k • a).val = k * a.val % M := by
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
def cpowN (s j R : ℕ) : ℕ := min (s ^ j) R
theorem cpow_iter (s R j : ℕ) : (fun y => min (s * y) R)^[j] (min 1 R) = min (s ^ j) R := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · by_cases h : s ^ j ≤ R
      · rw [min_eq_left h, Nat.mul_comm]
      · have hm : min (s ^ j) R = R := min_eq_right (by omega)
        rw [hm]
        have h1 : R ≤ s * R := Nat.le_mul_of_pos_left R hs
        have h2 : R ≤ s ^ j * s := by
          have := Nat.mul_le_mul_left (s ^ j) (show 1 ≤ s from hs); omega
        rw [min_eq_right h1, min_eq_right h2]
theorem cpowN_pt : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × ℕ => cpowN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have e : (fun x : ℕ × ℕ × ℕ => cpowN x.1 x.2.1 x.2.2) =
      fun x => ((fun (q : ℕ × ℕ) (y : ℕ) => min (q.1 * y) q.2) (x.1, x.2.2))^[x.2.1] (min 1 x.2.2) := by
    funext x; simp only [cpowN]; exact (cpow_iter x.1 x.2.2 x.2.1).symm
  rw [e]
  have h := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encPair encUnary (encPair encUnary encUnary)) (encState := encUnary)
    (par := fun x : ℕ × ℕ × ℕ => (x.1, x.2.2)) (count := fun x => x.2.1) (init := fun x => min 1 x.2.2)
    (step := fun (q : ℕ × ℕ) (y : ℕ) => min (q.1 * y) q.2)
    (encPar := encPair encUnary encUnary) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (growth := fun x => x.2.2) (PolyBounded.self.mono (fun x => by simp; omega))
    (fun x y => by simp only [encUnary_apply, List.length_replicate]; omega)
  exact h
@[fun_prop] theorem cpowN_pt' {γ : Type} {encIn : γ ↪ List Bool} {s j R : γ → ℕ}
    (hs : ComputableTidilyInPolyTime s encIn encUnary) (hj : ComputableTidilyInPolyTime j encIn encUnary)
    (hR : ComputableTidilyInPolyTime R encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => cpowN (s x) (j x) (R x)) encIn encUnary := by
  have h := cpowN_pt.comp (hs.prod (hj.prod hR))
  exact h
theorem cpowN_eq {s j R : ℕ} (h : s ^ j ≤ R) : cpowN s j R = s ^ j := min_eq_left h
theorem cpowN_le (s j R : ℕ) : cpowN s j R ≤ R := min_le_right _ _
def modpowN (s k M v : ℕ) : ℕ := min (s ^ k * v % M) M
theorem modpowN_eq {s k M v : ℕ} (hM : 0 < M) : modpowN s k M v = s ^ k * v % M :=
  min_eq_left (Nat.mod_lt _ hM).le
theorem modpow_iter (s M v k : ℕ) :
    (fun y => min (s * y % M) M)^[k] (min (v % M) M) = min (s ^ k * v % M) M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp
  · have hmin : ∀ a, min (a % M) M = a % M := fun a => min_eq_left (Nat.mod_lt _ hM).le
    induction k with
    | zero => simp [hmin]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hmin, hmin, hmin, Nat.mul_mod, Nat.mod_mod,
        ← Nat.mul_mod, pow_succ, Nat.mul_assoc, Nat.mul_comm s, Nat.mul_assoc]
      congr 1; ring
theorem modpowN_pt : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ => modpowN x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  have e : (fun x : ℕ × ℕ × ℕ × ℕ => modpowN x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => ((fun (q : ℕ × ℕ) (y : ℕ) => min (q.1 * y % q.2) q.2) (x.1, x.2.2.1))^[x.2.1]
        (min (x.2.2.2 % x.2.2.1) x.2.2.1) := by
    funext x; simp only [modpowN]; exact (modpow_iter _ _ _ _).symm
  rw [e]
  have h := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encPair encUnary (encPair encUnary (encPair encUnary encUnary))) (encState := encUnary)
    (par := fun x : ℕ × ℕ × ℕ × ℕ => (x.1, x.2.2.1)) (count := fun x => x.2.1)
    (init := fun x => min (x.2.2.2 % x.2.2.1) x.2.2.1)
    (step := fun (q : ℕ × ℕ) (y : ℕ) => min (q.1 * y % q.2) q.2)
    (encPar := encPair encUnary encUnary) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (growth := fun x => x.2.2.1) (PolyBounded.self.mono (fun x => by simp; omega))
    (fun x y => by simp only [encUnary_apply, List.length_replicate]; omega)
  exact h
@[fun_prop] theorem modpowN_pt' {γ : Type} {encIn : γ ↪ List Bool} {s k M v : γ → ℕ}
    (hs : ComputableTidilyInPolyTime s encIn encUnary) (hk : ComputableTidilyInPolyTime k encIn encUnary)
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => modpowN (s x) (k x) (M x) (v x)) encIn encUnary := by
  have h := modpowN_pt.comp (hs.prod (hk.prod (hM.prod hv)))
  exact h
def ulogN (b N : ℕ) : ℕ :=
  (fun y => y + min 1 (N + 1 - cpowN b (y + 1) (N + 1)))^[N] 0
theorem ulog_iter {b N : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    (fun y => y + min 1 (N + 1 - cpowN b (y + 1) (N + 1)))^[i] 0 = min i (Nat.log b N) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := Nat.one_le_pow (min i (Nat.log b 0) + 1) b (by omega)
      simp only [cpowN, Nat.log_zero_right] at this ⊢; omega
    have key : ∀ j, b ^ j ≤ N ↔ j ≤ Nat.log b N := fun j =>
      (Nat.le_log_iff_pow_le (by omega) (by omega)).symm
    simp only [cpowN]
    by_cases hi : i < Nat.log b N
    · have h1 : min i (Nat.log b N) = i := min_eq_left hi.le
      have h2 : b ^ (i + 1) ≤ N := (key _).2 hi
      rw [h1, min_eq_left (show b ^ (i + 1) ≤ N + 1 by omega)]
      have : min 1 (N + 1 - b ^ (i + 1)) = 1 := min_eq_left (by omega)
      rw [this]; omega
    · have h1 : min i (Nat.log b N) = Nat.log b N := min_eq_right (by omega)
      have h2 : ¬ b ^ (Nat.log b N + 1) ≤ N := fun h => by have := (key _).1 h; omega
      rw [h1]
      have : min 1 (N + 1 - min (b ^ (Nat.log b N + 1)) (N + 1)) = 0 := by
        have h3 : min (b ^ (Nat.log b N + 1)) (N + 1) = N + 1 := min_eq_right (by omega)
        simp [h3]
      rw [this]; omega
theorem ulogN_eq {b : ℕ} (hb : 2 ≤ b) (N : ℕ) : ulogN b N = Nat.log b N := by
  rw [ulogN, ulog_iter hb, min_eq_right]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Nat.log_le_self b N
theorem ulogN_pt : ComputableTidilyInPolyTime (fun x : ℕ × ℕ => ulogN x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  have e : (fun x : ℕ × ℕ => ulogN x.1 x.2) = fun x =>
      ((fun (q : ℕ × ℕ) (y : ℕ) => y + min 1 (q.2 + 1 - cpowN q.1 (y + 1) (q.2 + 1))) x)^[x.2] 0 := rfl
  rw [e]
  have h := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encPair encUnary encUnary) (encState := encUnary)
    (par := fun x : ℕ × ℕ => x) (count := fun x => x.2) (init := fun _ => 0)
    (step := fun (q : ℕ × ℕ) (y : ℕ) => y + min 1 (q.2 + 1 - cpowN q.1 (y + 1) (q.2 + 1)))
    (encPar := encPair encUnary encUnary) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x y => by simp only [encUnary_apply, List.length_replicate]; omega)
  exact h
@[fun_prop] theorem ulogN_pt' {γ : Type} {encIn : γ ↪ List Bool} {b N : γ → ℕ}
    (hb : ComputableTidilyInPolyTime b encIn encUnary) (hN : ComputableTidilyInPolyTime N encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => ulogN (b x) (N x)) encIn encUnary := by
  have h := ulogN_pt.comp (hb.prod hN)
  exact h
abbrev sz (l : List Instr) : ℕ := (encProg l).length
theorem sz_append (a b : List Instr) : sz (a ++ b) = sz a + sz b := len_encList_append _ _ _
theorem sz_nil : sz [] = 0 := rfl
theorem sz_flatten (L : List (List Instr)) : sz L.flatten = (L.map sz).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatten_cons, sz_append, ih]
section
variable {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
theorem one_le_prod {k : α → ℕ} (hk : ∀ a, 1 ≤ k a) (l : List α) : 1 ≤ (l.map k).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have := Nat.mul_le_mul (hk a) ih
    simpa using this
theorem prod_prefix_le {k : α → ℕ} (hk : ∀ a, 1 ≤ k a) {l m : List α} (h : l <+: m) :
    (l.map k).prod ≤ (m.map k).prod := by
  obtain ⟨t, rfl⟩ := h
  rw [List.map_append, List.prod_append]
  exact Nat.le_mul_of_pos_right _ (one_le_prod hk t)
theorem linFold_pt {list : γ → List α} {init : γ → List Instr} {F : α → List Instr → List Instr}
    {k : α → ℕ} {K : γ → ℕ}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hinit : ComputableTidilyInPolyTime init encIn encProg)
    (hF : ComputableTidilyInPolyTime (fun q : List Instr × α => F q.2 q.1) (encPair encProg encA) encProg)
    (hlin : ∀ a P, sz (F a P) ≤ sz (F a []) + k a * sz P) (hk : ∀ a, 1 ≤ k a)
    (hK : PolyBounded (fun x => (encIn x).length) K) (hprod : ∀ x, ((list x).map k).prod ≤ K x) :
    ComputableTidilyInPolyTime (fun x => (list x).foldl (fun P a => F a P) (init x)) encIn encProg := by
  have hF0 : ComputableTidilyInPolyTime (fun a : α => F a []) encA encProg := by
    have h := hF.comp ((ComputableTidilyInPolyTime.const (encIn := encA) ([] : List Instr)).prod
      (ComputableTidilyInPolyTime.id' (encIn := encA)))
    exact h
  obtain ⟨c, d, hcd⟩ := hF0.polyBounded_length.exists_le
  set A : γ → ℕ := fun x => c * ((encList encA (list x)).length + 1) ^ d with hA
  have hAx : ∀ x a, a ∈ list x → sz (F a []) ≤ A x := fun x a ha =>
    (hcd a).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_right (len_le_len_encList_of_mem encA ha) 1) d))
  have hApb : PolyBounded (fun x => (encIn x).length) A :=
    (PolyBounded.const c).mul ((hlist.polyBounded_length.add (PolyBounded.const 1)).pow d)
  refine (ComputableTidilyInPolyTime.foldl_spec hlist hinit hF
    (fun x consumed state => sz state ≤ (consumed.map k).prod * (sz (init x) + consumed.length * A x))
    (fun x => by simp) ?_
    ((hK.mul (hinit.polyBounded_length.add ((hlist.polyBounded_length).mul hApb)))) ?_).1
  · intro x consumed state value hpre hs
    have hv : value ∈ list x := hpre.subset (by simp)
    have h1 := hlin value state
    have h2 := hAx x value hv
    have hP := one_le_prod hk consumed
    have hkv := hk value
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, Nat.mul_one, List.length_append, List.length_singleton]
    calc sz (F value state) ≤ A x + k value * ((consumed.map k).prod *
          (sz (init x) + consumed.length * A x)) := by
          have := Nat.mul_le_mul_left (k value) hs; omega
      _ ≤ (consumed.map k).prod * k value * (sz (init x) + (consumed.length + 1) * A x) := by
          have e1 : (consumed.map k).prod * k value * (sz (init x) + (consumed.length + 1) * A x) =
              (consumed.map k).prod * k value * (sz (init x) + consumed.length * A x) +
              (consumed.map k).prod * k value * A x := by ring
          have e2 : k value * ((consumed.map k).prod * (sz (init x) + consumed.length * A x)) =
              (consumed.map k).prod * k value * (sz (init x) + consumed.length * A x) := by ring
          rw [e1, e2]
          have : A x ≤ (consumed.map k).prod * k value * A x :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hP hkv)
          omega
  · intro x consumed state hpre hs
    refine hs.trans (Nat.mul_le_mul ((prod_prefix_le hk hpre).trans (hprod x)) ?_)
    have hl : consumed.length ≤ (encList encA (list x)).length :=
      hpre.length_le.trans (length_le_len_encList encA _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
end
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
theorem foldl_congr_mem {α β : Type} {f g : β → α → β} : ∀ (l : List α) (init : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | a :: l, init, h => by
    simp only [List.foldl_cons]
    rw [h a (by simp) init]
    exact foldl_congr_mem l _ (fun b hb => h b (by simp [hb]))
theorem map_val_finRange (N : ℕ) : (List.finRange N).map Fin.val = List.range N :=
  List.ext_getElem (by simp) (by simp)
theorem sz_copies (l : List ℕ) (A B : ℕ → List Instr) (P : List Instr) :
    sz ((l.map fun i => A i ++ P ++ B i).flatten) =
      sz ((l.map fun i => A i ++ [] ++ B i).flatten) + l.length * sz P := by
  induction l with
  | nil => simp [sz_nil]
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, sz_append, ih, List.length_cons, sz_nil]
    ring
def fT : List Instr :=
  [Instr.pair] ++ ([Instr.wire [0, 1]] ++ [Instr.add] ++ [Instr.comp]) ++ [Instr.comp]
theorem fSumList_eq (l : List (List Instr)) :
    fSumList l = l.flatten ++ [Instr.const 0 1] ++ (List.replicate l.length fT).flatten := by
  induction l with
  | nil => simp [fSumList]
  | cons p ps ih =>
    rw [fSumList, ih, fSum, List.length_cons, List.replicate_succ', List.flatten_append]
    simp [fT]
def aT (M : ℕ) : List Instr :=
  [Instr.pair] ++ ([Instr.wire ((List.range (2 * M)).map fun k => k)] ++ mCyclicAdd M ++
    [Instr.comp]) ++ [Instr.comp]
theorem mArraySumList_eq (M : ℕ) (l : List (List Instr)) :
    mArraySumList M l = l.flatten ++ [Instr.const 0 M] ++ (List.replicate l.length (aT M)).flatten := by
  induction l with
  | nil => simp [mArraySumList]
  | cons p ps ih =>
    rw [mArraySumList, ih, mArraySum, List.length_cons, List.replicate_succ', List.flatten_append]
    simp [aT]
def nStageX (M s n ev : ℕ) : List Instr :=
  ((List.range (n * s)).map fun k => mArraySumList M ((List.range s).map fun i =>
      [Instr.wire ((List.range M).map fun jj : ℕ =>
        i * (n * M) + ((k % n) * M + (jj % M + (M - i * k * ev % M)) % M))])).flatten
    ++ [Instr.bundle (n * s)]
theorem mCyclicStageX_eq (M s n : ℕ) [NeZero M] (e : ZMod M) :
    mCyclicStageX M s n e = nStageX M s n e.val := by
  simp only [mCyclicStageX, nStageX, val_sub_eq, ZMod.val_natCast, val_nsmul_eq]
def nStage (M s n ev : ℕ) : List Instr := [Instr.flat (flatten (nStageX M s n ev))]
def nLayer (M s n ev : ℕ) (P : List Instr) : List Instr :=
  ((List.range s).map fun i =>
      [Instr.wire ((List.range (n * M)).map fun q => (i + s * (q / M)) * M + q % M)] ++ P ++
        [Instr.comp]).flatten ++ [Instr.bundle s] ++ nStage M s n ev ++ [Instr.comp]
theorem mCyclicLayer_eq (M s n : ℕ) [NeZero M] (e : ZMod M) (P : List Instr) :
    mCyclicLayer M s n e P = nLayer M s n e.val P := by
  simp only [mCyclicLayer, nLayer, mCyclicStage, nStage, mCyclicStageX_eq]
theorem sz_nLayer (M s n ev : ℕ) (P : List Instr) :
    sz (nLayer M s n ev P) = sz (nLayer M s n ev []) + s * sz P := by
  simp only [nLayer, sz_append]
  rw [sz_copies (List.range s) (fun i => [Instr.wire ((List.range (n * M)).map
    fun q => (i + s * (q / M)) * M + q % M)]) (fun _ => [Instr.comp]) P, List.length_range]
  ring
theorem mCyclicRadix_zero (M s : ℕ) (e : ZMod M) :
    mCyclicRadix M s 0 e = [Instr.wire ((List.range M).map fun k => k)] := by
  simp [mCyclicRadix]
theorem mCyclicRadix_fold (M s : ℕ) : ∀ (r : ℕ) (e : ZMod M), mCyclicRadix M s r e =
    ((List.range r).map fun j => (s ^ j, s ^ (r - 1 - j) • e)).foldl
      (fun P a => mCyclicLayer M s a.1 a.2 P) [Instr.wire ((List.range M).map fun k => k)]
  | 0, e => mCyclicRadix_zero M s e
  | r + 1, e => by
    rw [show mCyclicRadix M s (r + 1) e = mCyclicLayer M s (s ^ r) e (mCyclicRadix M s r (s • e))
      from rfl, mCyclicRadix_fold M s r (s • e), List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      show r + 1 - 1 - r = 0 by omega, pow_zero, one_smul]
    congr 2
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    rw [smul_smul, ← pow_succ, show r - 1 - j + 1 = r + 1 - 1 - j by omega]
def radL (M s t R ev : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range t).map fun j => ((M, s), (cpowN s j R, modpowN s (t - 1 - j) M ev))
def radBase (M : ℕ) : List Instr := [Instr.wire ((List.range M).map fun k => k)]
def radixF (M s r R ev : ℕ) : List Instr :=
  (radL M s (min r (ulogN s R)) R ev).foldl (fun P a => nLayer a.1.1 a.1.2 a.2.1 a.2.2 P) (radBase M)
theorem radixF_eq (M s r : ℕ) [NeZero M] (hs : 2 ≤ s) (e : ZMod M) :
    radixF M s r (s ^ r) e.val = mCyclicRadix M s r e := by
  have ht : min r (ulogN s (s ^ r)) = r := by
    rw [ulogN_eq hs, Nat.log_pow (by omega)]; simp
  rw [mCyclicRadix_fold, radixF, ht, radL, List.foldl_map, List.foldl_map]
  refine foldl_congr_mem _ _ (fun j hj P => ?_)
  have hj := List.mem_range.mp hj
  simp only
  rw [mCyclicLayer_eq, cpowN_eq (Nat.pow_le_pow_right (by omega) hj.le),
    modpowN_eq (Nat.pos_of_ne_zero (NeZero.ne M)), val_nsmul_eq]
def nForwardPair (M s r R ev : ℕ) : List Instr :=
  ((List.range 2).map fun b =>
      [Instr.wire ((List.range (R * M)).map fun k => b * (R * M) + k)] ++
        radixF M s r R ev ++ [Instr.comp]).flatten ++ [Instr.bundle 2]
theorem mForwardPair_eq (M s r : ℕ) [NeZero M] (hs : 2 ≤ s) (e : ZMod M) :
    mForwardPair M s r e = nForwardPair M s r (s ^ r) e.val := by
  simp only [mForwardPair, nForwardPair, radixF_eq M s r hs e]
theorem sz_mPointwise (M n : ℕ) (P : List Instr) :
    sz (mPointwise M n P) = sz (mPointwise M n []) + n * sz P := by
  simp only [mPointwise, sz_append]
  rw [sz_copies (List.range n) (fun k => [Instr.wire ((List.range (2 * M)).map
    fun q => q / M * (n * M) + (k * M + q % M))]) (fun _ => [Instr.comp]) P, List.length_range]
  ring
def negT (M R : ℕ) : List Instr :=
  [Instr.wire ((List.range (R * M)).map fun q => (R - q / M % R) % R * M + q % M)]
def nCyclicProduct (M s r R ev : ℕ) (P : List Instr) : List Instr :=
  nForwardPair M s r R ev ++ (mPointwise M R P ++ (radixF M s r R ev ++ negT M R ++
    [Instr.comp]) ++ [Instr.comp]) ++ [Instr.comp]
theorem mCyclicProduct_eq (M s r : ℕ) [NeZero M] (hs : 2 ≤ s) (e : ZMod M) (P : List Instr) :
    mCyclicProduct M s r e P = nCyclicProduct M s r (s ^ r) e.val P := by
  have : NeZero (s ^ r) := ⟨by positivity⟩
  simp only [mCyclicProduct, nCyclicProduct, mForwardPair_eq M s r hs e, radixF_eq M s r hs e, negT,
    val_neg_eq, ZMod.val_natCast]
theorem sz_nCyclicProduct (M s r R ev : ℕ) (P : List Instr) :
    sz (nCyclicProduct M s r R ev P) = sz (nCyclicProduct M s r R ev []) + R * sz P := by
  simp only [nCyclicProduct, sz_append]
  rw [sz_mPointwise M R P]
  ring
def nSchoolX (M : ℕ) : List Instr :=
  ((List.range M).map fun k => fSumList ((List.range M).map fun i =>
      [Instr.wire ((List.range 2).map fun b =>
        b * M + (if b = 0 then i % M else (k % M + (M - i % M)) % M))] ++
        [Instr.mul] ++ [Instr.comp])).flatten ++ [Instr.bundle M] ++
    [Instr.wire ((List.range M).map fun k => k * 1 + 0)] ++ [Instr.comp]
theorem mSchoolX_eq (M : ℕ) [NeZero M] : mSchoolX M = nSchoolX M := by
  simp only [mSchoolX, nSchoolX, val_sub_eq, ZMod.val_natCast]
def nSchoolbook (M : ℕ) : List Instr := [Instr.flat (flatten (nSchoolX M))]
theorem mCyclicSchoolbook_eq (M : ℕ) [NeZero M] : mCyclicSchoolbook M = nSchoolbook M := by
  simp only [mCyclicSchoolbook, nSchoolbook, mSchoolX_eq]
def nSplitInput (m n L : ℕ) : List Instr :=
  ((List.range (2 * (L * m))).map fun q =>
      if q % (L * m) / m < n then
        [Instr.wire [q / (L * m) * (m * n) + (n * (q % (L * m) % m) + q % (L * m) / m) % (m * n)]]
      else [Instr.const 0 1]).flatten ++ [Instr.bundle (2 * (L * m))] ++
    [Instr.wire ((List.range (2 * (L * m))).map fun q => q * 1 + 0)] ++ [Instr.comp]
theorem mSplitInput_eq (m n L : ℕ) : mSplitInput m n L = nSplitInput m n L := by
  simp only [mSplitInput, nSplitInput, ZMod.val_natCast]
def nScatterX (N K m n : ℕ) : List Instr :=
  ((List.range K).map fun t => fSumList ((((List.range N).filter fun i =>
      decide ((n * (i % m) + i / m) % (m * n) = t))).map fun i => [Instr.wire [i]])).flatten ++
    [Instr.bundle K] ++ [Instr.wire ((List.range K).map fun t => t * 1 + 0)] ++ [Instr.comp]
def nRecombine (m n L : ℕ) : List Instr := [Instr.flat (flatten (nScatterX (L * m) (m * n) m n))]
theorem filter_finRange_map (N t : ℕ) (g : ℕ → ℕ) :
    (((List.finRange N).filter fun i => decide (g i.val = t)).map fun i => [Instr.wire [i.val]]) =
      (((List.range N).filter fun i => decide (g i = t)).map fun i => [Instr.wire [i]]) := by
  rw [← map_val_finRange, List.filter_map, List.map_map]
  rfl
theorem mCoefficientRecombine_eq (m n L : ℕ) : mCoefficientRecombine m n L = nRecombine m n L := by
  have h : ∀ t, (((List.finRange (L * m)).filter fun i =>
      decide ((n * (i.val % m) + i.val / m) % (m * n) = t)).map fun i => [Instr.wire [i.val]]) =
      (((List.range (L * m)).filter fun i => decide ((n * (i % m) + i / m) % (m * n) = t)).map
        fun i => [Instr.wire [i]]) :=
    fun t => filter_finRange_map (L * m) t (fun q => (n * (q % m) + q / m) % (m * n))
  simp only [mCoefficientRecombine, nRecombine, nScatterX, mScatterX, ZMod.val_natCast, h]
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem app {a b : γ → List Instr} (ha : ComputableTidilyInPolyTime a encIn encProg)
    (hb : ComputableTidilyInPolyTime b encIn encProg) :
    ComputableTidilyInPolyTime (fun x => a x ++ b x) encIn encProg :=
  ComputableTidilyInPolyTime.listAppend' ha hb
theorem sing {i : γ → Instr} (hi : ComputableTidilyInPolyTime i encIn encInstr) :
    ComputableTidilyInPolyTime (fun x => [i x]) encIn encProg :=
  ComputableTidilyInPolyTime.cons' hi (ComputableTidilyInPolyTime.const [])
theorem cP (l : List Instr) : ComputableTidilyInPolyTime (fun _ : γ => l) encIn encProg :=
  ComputableTidilyInPolyTime.const l
theorem tab_pt {n : γ → ℕ} {f : γ → ℕ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary) :
    ComputableTidilyInPolyTime (fun x => (List.range (n x)).map (f x)) encIn (encList encUnary) :=
  ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hn) hf
theorem mapR_pt {n : γ → ℕ} {f : γ → ℕ → List Instr} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encProg) :
    ComputableTidilyInPolyTime (fun x => (List.range (n x)).map (f x)) encIn (encList encProg) :=
  ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hn) hf
theorem flatL_pt {l : γ → List (List Instr)} (hl : ComputableTidilyInPolyTime l encIn (encList encProg)) :
    ComputableTidilyInPolyTime (fun x => (l x).flatten) encIn encProg :=
  (ComputableTidilyInPolyTime.flatten encInstr).comp hl
theorem flatR_pt {n : γ → ℕ} {f : γ → ℕ → List Instr} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encProg) :
    ComputableTidilyInPolyTime (fun x => ((List.range (n x)).map (f x)).flatten) encIn encProg :=
  flatL_pt (mapR_pt hn hf)
theorem wireTab_pt {n : γ → ℕ} {f : γ → ℕ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire ((List.range (n x)).map (f x))]) encIn encProg :=
  sing (Instr.wire_pt' (tab_pt hn hf))
theorem bundle1 {k : γ → ℕ} (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.bundle (k x)]) encIn encProg :=
  sing (Instr.bundle_pt' hk)
theorem decEq_pt {l r : γ → ℕ} (hl : ComputableTidilyInPolyTime l encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (l x = r x)) encIn encBool :=
  ComputableTidilyInPolyTime.of_enc_eq (ComputableTidilyInPolyTime.unary_beq hl hr)
    (fun x => by by_cases h : l x = r x <;> simp [h])
theorem fSumList_pt {l : γ → List (List Instr)}
    (hl : ComputableTidilyInPolyTime l encIn (encList encProg)) :
    ComputableTidilyInPolyTime (fun x => fSumList (l x)) encIn encProg := by
  have e : (fun x => fSumList (l x)) = fun x =>
      (l x).flatten ++ [Instr.const 0 1] ++ (List.replicate (l x).length fT).flatten := by
    funext x; exact fSumList_eq _
  rw [e]
  exact app (app (flatL_pt hl) (cP _)) (flatL_pt (ComputableTidilyInPolyTime.replicate
    (length_pt' hl) (ComputableTidilyInPolyTime.const _)))
theorem mCyclicAdd_pt {M : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mCyclicAdd (M x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (M x)).map fun j =>
        [Instr.wire ((List.range 2).map fun b => b * M x + j)] ++ [Instr.add] ++ [Instr.comp]).flatten
      ++ [Instr.bundle (M x)] ++ [Instr.wire ((List.range (M x)).map fun k => k * 1 + 0)] ++
      [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt hM ?_) (bundle1 hM)) (wireTab_pt hM (by fun_prop))) (cP _)
  exact app (app (wireTab_pt (by fun_prop) (by fun_prop)) (cP _)) (cP _)
theorem aT_pt {M : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => aT (M x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => [Instr.pair] ++ ([Instr.wire ((List.range (2 * M x)).map
      fun k => k)] ++ mCyclicAdd (M x) ++ [Instr.comp]) ++ [Instr.comp]) encIn encProg
  exact app (app (cP _) (app (app (wireTab_pt (by fun_prop) (by fun_prop)) (mCyclicAdd_pt hM))
    (cP _))) (cP _)
theorem mArraySumList_pt {M : γ → ℕ} {l : γ → List (List Instr)}
    (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hl : ComputableTidilyInPolyTime l encIn (encList encProg)) :
    ComputableTidilyInPolyTime (fun x => mArraySumList (M x) (l x)) encIn encProg := by
  have e : (fun x => mArraySumList (M x) (l x)) = fun x =>
      (l x).flatten ++ [Instr.const 0 (M x)] ++ (List.replicate (l x).length (aT (M x))).flatten := by
    funext x; exact mArraySumList_eq _ _
  rw [e]
  exact app (app (flatL_pt hl) (sing (Instr.const_pt' (ComputableTidilyInPolyTime.const _) hM)))
    (flatL_pt (ComputableTidilyInPolyTime.replicate (length_pt' hl) (aT_pt hM)))
variable {M s n ev : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
  (hs : ComputableTidilyInPolyTime s encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
  (hev : ComputableTidilyInPolyTime ev encIn encUnary)
include hM hs hn hev
theorem nStageX_pt : ComputableTidilyInPolyTime (fun x => nStageX (M x) (s x) (n x) (ev x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (n x * s x)).map fun k =>
      mArraySumList (M x) ((List.range (s x)).map fun i =>
      [Instr.wire ((List.range (M x)).map fun jj : ℕ =>
        i * (n x * M x) + ((k % n x) * M x + (jj % M x + (M x - i * k * ev x % M x)) % M x))])).flatten
    ++ [Instr.bundle (n x * s x)]) encIn encProg
  refine app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop))
  refine mArraySumList_pt (by fun_prop) (mapR_pt (by fun_prop) ?_)
  exact wireTab_pt (by fun_prop) (by fun_prop)
theorem nStage_pt : ComputableTidilyInPolyTime (fun x => nStage (M x) (s x) (n x) (ev x)) encIn encProg :=
  sing (Instr.flat_pt' (flatten_pt' (nStageX_pt hM hs hn hev)))
theorem nLayer_pt {P : γ → List Instr} (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => nLayer (M x) (s x) (n x) (ev x) (P x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (s x)).map fun i =>
      [Instr.wire ((List.range (n x * M x)).map fun q => (i + s x * (q / M x)) * M x + q % M x)] ++ P x ++
        [Instr.comp]).flatten ++ [Instr.bundle (s x)] ++ nStage (M x) (s x) (n x) (ev x) ++
        [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt hs ?_) (bundle1 hs)) (nStage_pt hM hs hn hev)) (cP _)
  exact app (app (wireTab_pt (by fun_prop) (by fun_prop)) (hP.comp (ComputableTidilyInPolyTime.fst _ _)))
    (cP _)
end
theorem pow_ulog_le (s R t : ℕ) (ht : t ≤ ulogN s R) : (max s 1) ^ t ≤ max R 1 := by
  rcases Nat.lt_or_ge s 2 with h | h
  · rw [show max s 1 = 1 by omega, one_pow]; exact le_max_right _ _
  · rw [ulogN_eq h] at ht
    rw [show max s 1 = s by omega]
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp at ht; subst ht; simp
    · exact ((Nat.pow_le_pow_right (by omega) ht).trans (Nat.pow_log_le_self s (by omega))).trans
        (le_max_left _ _)
theorem radL_pt {γ : Type} {encIn : γ ↪ List Bool} {M s t R ev : γ → ℕ}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (ht : ComputableTidilyInPolyTime t encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => radL (M x) (s x) (t x) (R x) (ev x)) encIn
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  show ComputableTidilyInPolyTime (fun x => (List.range (t x)).map fun j =>
      ((M x, s x), (cpowN (s x) j (R x), modpowN (s x) (t x - 1 - j) (M x) (ev x)))) encIn _
  exact ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp ht) (by fun_prop)
theorem radixF_pt {γ : Type} {encIn : γ ↪ List Bool} {M s r R ev : γ → ℕ}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => radixF (M x) (s x) (r x) (R x) (ev x)) encIn encProg := by
  have hF : ComputableTidilyInPolyTime (fun q : List Instr × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      nLayer q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 q.1)
      (encPair encProg (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encProg :=
    nLayer_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hbase : ComputableTidilyInPolyTime (fun x => radBase (M x)) encIn encProg :=
    wireTab_pt hM (by fun_prop)
  refine linFold_pt (k := fun a => max a.1.2 1) (K := fun x => max (R x) 1)
    (radL_pt hM hs (by fun_prop) hR hev) hbase hF ?_ (fun a => le_max_right _ _) ?_ ?_
  · intro a P
    rw [sz_nLayer]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _
  · exact (hR.polyBounded.add (PolyBounded.const 1)).mono (fun x => by omega)
  · intro x
    have e : ((radL (M x) (s x) (min (r x) (ulogN (s x) (R x))) (R x) (ev x)).map
        fun a => max a.1.2 1) = List.replicate (min (r x) (ulogN (s x) (R x))) (max (s x) 1) := by
      rw [radL, List.map_map]
      show List.map (fun _ => max (s x) 1) _ = _
      rw [List.map_const', List.length_range]
    rw [e, List.prod_replicate]
    exact pow_ulog_le _ _ _ (min_le_right _ _)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem nForwardPair_pt {M s r R ev : γ → ℕ}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nForwardPair (M x) (s x) (r x) (R x) (ev x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range 2).map fun b =>
      [Instr.wire ((List.range (R x * M x)).map fun k => b * (R x * M x) + k)] ++
        radixF (M x) (s x) (r x) (R x) (ev x) ++ [Instr.comp]).flatten ++ [Instr.bundle 2]) encIn encProg
  refine app (flatR_pt (by fun_prop) ?_) (cP _)
  exact app (app (wireTab_pt (by fun_prop) (by fun_prop))
    (radixF_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))) (cP _)
theorem mPointwise_pt {M n : γ → ℕ} {P : γ → List Instr}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mPointwise (M x) (n x) (P x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (n x)).map fun k =>
      [Instr.wire ((List.range (2 * M x)).map fun q => q / M x * (n x * M x) + (k * M x + q % M x))] ++
        P x ++ [Instr.comp]).flatten ++ [Instr.bundle (n x)]) encIn encProg
  refine app (flatR_pt hn ?_) (bundle1 hn)
  exact app (app (wireTab_pt (by fun_prop) (by fun_prop)) (hP.comp (ComputableTidilyInPolyTime.fst _ _)))
    (cP _)
theorem negT_pt {M R : γ → ℕ}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => negT (M x) (R x)) encIn encProg :=
  wireTab_pt (by fun_prop) (by fun_prop)
theorem nCyclicProduct_pt {M s r R ev : γ → ℕ} {P : γ → List Instr}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => nCyclicProduct (M x) (s x) (r x) (R x) (ev x) (P x)) encIn
      encProg := by
  show ComputableTidilyInPolyTime (fun x => nForwardPair (M x) (s x) (r x) (R x) (ev x) ++
    (mPointwise (M x) (R x) (P x) ++ (radixF (M x) (s x) (r x) (R x) (ev x) ++ negT (M x) (R x) ++
    [Instr.comp]) ++ [Instr.comp]) ++ [Instr.comp]) encIn encProg
  exact app (app (nForwardPair_pt hM hs hr hR hev) (app (app (mPointwise_pt hM hR hP)
    (app (app (radixF_pt hM hs hr hR hev) (negT_pt hM hR)) (cP _))) (cP _))) (cP _)
theorem nSchoolX_pt {M : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nSchoolX (M x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (M x)).map fun k =>
      fSumList ((List.range (M x)).map fun i =>
      [Instr.wire ((List.range 2).map fun b =>
        b * M x + (if b = 0 then i % M x else (k % M x + (M x - i % M x)) % M x))] ++
        [Instr.mul] ++ [Instr.comp])).flatten ++ [Instr.bundle (M x)] ++
    [Instr.wire ((List.range (M x)).map fun k => k * 1 + 0)] ++ [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt hM ?_) (bundle1 hM)) (wireTab_pt hM (by fun_prop))) (cP _)
  refine fSumList_pt (mapR_pt (by fun_prop) ?_)
  refine app (app (wireTab_pt (by fun_prop) ?_) (cP _)) (cP _)
  refine ComputableTidilyInPolyTime.unary_add.comp (ComputableTidilyInPolyTime.prod (by fun_prop) ?_)
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop) (by fun_prop)) (by fun_prop)
    (by fun_prop)
theorem nSchoolbook_pt {M : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nSchoolbook (M x)) encIn encProg :=
  sing (Instr.flat_pt' (flatten_pt' (nSchoolX_pt hM)))
theorem nSplitInput_pt {m n L : γ → ℕ} (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hL : ComputableTidilyInPolyTime L encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nSplitInput (m x) (n x) (L x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (2 * (L x * m x))).map fun q =>
      if q % (L x * m x) / m x < n x then
        [Instr.wire [q / (L x * m x) * (m x * n x) +
          (n x * (q % (L x * m x) % m x) + q % (L x * m x) / m x) % (m x * n x)]]
      else [Instr.const 0 1]).flatten ++ [Instr.bundle (2 * (L x * m x))] ++
    [Instr.wire ((List.range (2 * (L x * m x))).map fun q => q * 1 + 0)] ++ [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop)))
    (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
  refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop)
    (by fun_prop)) ?_ (cP _)
  exact sing (Instr.wire_pt' (ComputableTidilyInPolyTime.cons' (by fun_prop)
    (ComputableTidilyInPolyTime.const [])))
theorem nScatterX_pt {N K m n : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hK : ComputableTidilyInPolyTime K encIn encUnary) (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nScatterX (N x) (K x) (m x) (n x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (K x)).map fun t =>
      fSumList ((((List.range (N x)).filter fun i =>
      decide ((n x * (i % m x) + i / m x) % (m x * n x) = t))).map fun i => [Instr.wire [i]])).flatten ++
    [Instr.bundle (K x)] ++ [Instr.wire ((List.range (K x)).map fun t => t * 1 + 0)] ++
    [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt hK ?_) (bundle1 hK)) (wireTab_pt hK (by fun_prop))) (cP _)
  refine fSumList_pt (ComputableTidilyInPolyTime.mapWithInput
    (ComputableTidilyInPolyTime.filterWithInput (ComputableTidilyInPolyTime.range.comp (by fun_prop))
      (decEq_pt (by fun_prop) (by fun_prop))) ?_)
  exact sing (Instr.wire_pt' (ComputableTidilyInPolyTime.cons' (by fun_prop)
    (ComputableTidilyInPolyTime.const [])))
theorem fSum_pt {a b : γ → List Instr} (ha : ComputableTidilyInPolyTime a encIn encProg)
    (hb : ComputableTidilyInPolyTime b encIn encProg) :
    ComputableTidilyInPolyTime (fun x => fSum (a x) (b x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => a x ++ b x ++ [Instr.pair] ++
    ([Instr.wire [0, 1]] ++ [Instr.add] ++ [Instr.comp]) ++ [Instr.comp]) encIn encProg
  exact app (app (app (app ha hb) (cP _)) (cP _)) (cP _)
theorem fNeg_pt {a : γ → List Instr} (ha : ComputableTidilyInPolyTime a encIn encProg) :
    ComputableTidilyInPolyTime (fun x => fNeg (a x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => a x ++ [Instr.neg] ++ [Instr.comp]) encIn encProg
  exact app (app ha (cP _)) (cP _)
theorem wire1_pt {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire [f x]]) encIn encProg :=
  sing (Instr.wire_pt' (ComputableTidilyInPolyTime.cons' hf (ComputableTidilyInPolyTime.const [])))
theorem nRecombine_pt {m n L : γ → ℕ} (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hL : ComputableTidilyInPolyTime L encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nRecombine (m x) (n x) (L x)) encIn encProg :=
  sing (Instr.flat_pt' (flatten_pt' (nScatterX_pt (by fun_prop) (by fun_prop) hm hn)))
end
end AlmostLinearModComp.Composition.PF
end


