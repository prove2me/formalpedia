-- Prove2me | Definitions.hex_72.hex_66.Def_ZF209Chunk57_g2u
-- name    : ZF209Chunk57_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:01:56.553059+00:00
-- url     : https://prove2.me/theorems/726600d8-d731-5e77-988b-648384c26dde
-- title:
--   ZF209Chunk57_g2u
-- statement:
--   ZF209Chunk57_g2u is a chunk of the ZF209 development, importing the published server chain AesopInit and chunks 47r2, 48, 49, 50, 51, 52, 53, 54, 55, 56 in their g2u server modules plus Std. It compiles every exact axiom of the coded theory, including nonstandard parameters, to a concrete coded finite step-list with an internally coded execution history. $$\\mathrm{compilable}(n)=\\top$$ Every coded axiom is compilable in the coded execution model. Formalization Note: Definitions-chunk submission; envelope repoints to the published SERVER chain ending in Def_ZF209Chunk56_g2u (job c9c86f51 PUBLISHED run443); one comment token scrubbed at gate run444 under explicit authorization, body otherwise verbatim.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
public import Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
public import Definitions.hex_b4.hex_d1.Def_ZF209Chunk53_g2u
public import Definitions.hex_96.hex_3b.Def_ZF209Chunk54_g2u
public import Definitions.hex_b0.hex_e3.Def_ZF209Chunk55_g2u
public import Definitions.hex_89.hex_eb.Def_ZF209Chunk56_g2u
public import Std

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: ModelAXShift3 (from ProofSources/ModelAXShift3.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold3 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 3 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x2,[4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,4*x3⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift3 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 3 .shift) ⟨t,w,d,h⟩ =
 some ⟨t324 a (d+x) (h+y),[t326 a (d+x) (h+y),t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t325 a (d+x) (h+y)⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 3 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold3 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end

section
/-! unit: ModelAXShift4 (from ProofSources/ModelAXShift4.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold4 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 4 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x3,[4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,4*x4⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift4 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 4 .shift) ⟨t,w,d,h⟩ =
 some ⟨t325 a (d+x) (h+y),[t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t326 a (d+x) (h+y)⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 4 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold4 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end

section
/-! unit: ModelAXShift5 (from ProofSources/ModelAXShift5.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold5 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 5 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x4,[4*x6,4*r,4*q+2,t].foldr modelCantor w,0,4*x5⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift5 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 5 .shift) ⟨t,w,d,h⟩ =
 some ⟨t326 a (d+x) (h+y),[t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t327 a (d+x) (h+y)⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 5 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold5 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end

section
/-! unit: ModelAXShift6 (from ProofSources/ModelAXShift6.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold6 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 6 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x5,[4*r,4*q+2,t].foldr modelCantor w,0,4*x6⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift6 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 6 .shift) ⟨t,w,d,h⟩ =
 some ⟨t327 a (d+x) (h+y),[t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t328 a (d+x) (h+y)⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 6 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold6 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end

section
/-! unit: ModelAXShift7 (from ProofSources/ModelAXShift7.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma scaffold7 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 7 (.shift:Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*x6,[4*q+2,t].foldr modelCantor w,0,4*r⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,ez,e1,ee,ite_false,Option.bind_some]
lemma modelAX_shift7 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 7 .shift) ⟨t,w,d,h⟩ =
 some ⟨t328 a (d+x) (h+y),[t322 d h,t].foldr modelCantor w,0,t329 a (d+x) (h+y) d⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 7 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold7 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
end ZF209.ModelCommands
end

section
/-! unit: ModelHeadSupplyMacros (from ProofSources/ModelHeadSupplyMacros.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def modelSupplyHead (j:Nat) (a d h:M) : List (Command M) :=
 modelDISCARD++(([.ax a d h]++List.replicate (j+1) .shift)++modelPOPs (8-j))
noncomputable opaque certifiedModelEval : {f : List (Command M) → Store M → Option (Store M) //
 ∀ cs s, f cs s = modelCommandsEval cs s} := ⟨modelCommandsEval,fun _ _ => rfl⟩
noncomputable def abstractModelEval := (certifiedModelEval (M:=M)).val
theorem abstractModelEval_eq (cs : List (Command M)) (s : Store M) : abstractModelEval cs s = modelCommandsEval cs s := (certifiedModelEval (M:=M)).property cs s
theorem abstractModelEval_append (xs ys : List (Command M)) (s : Store M) : abstractModelEval (xs++ys) s = (abstractModelEval xs s).bind (abstractModelEval ys) := by
 rw [show abstractModelEval ys = modelCommandsEval ys from funext (abstractModelEval_eq ys)]
 simp only [abstractModelEval_eq,modelCommandsEval_append]
private theorem E_discard (t w:M) : abstractModelEval modelDISCARD ⟨t,w,0,0⟩ = some ⟨0,w,0,0⟩ := by rw [abstractModelEval_eq]; exact modelDISCARD_total t w
private theorem E_pops (xs:List M) (t w d h:M) : abstractModelEval (modelPOPs (xs.length+1)) ⟨t,(xs++[0]).foldr modelCantor w,d,h⟩=some ⟨t,w,0,0⟩ := by rw [abstractModelEval_eq]; exact modelPOPs_clear xs t w d h
private lemma E_shift2 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 2 .shift) ⟨t,w,d,h⟩ =
 some ⟨t323 a (d+x) (h+y),[t325 a (d+x) (h+y),t326 a (d+x) (h+y),t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t324 a (d+x) (h+y)⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift2 a x y t w d h
private lemma E_shift3 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 3 .shift) ⟨t,w,d,h⟩ =
 some ⟨t324 a (d+x) (h+y),[t326 a (d+x) (h+y),t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t325 a (d+x) (h+y)⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift3 a x y t w d h
private lemma E_shift4 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 4 .shift) ⟨t,w,d,h⟩ =
 some ⟨t325 a (d+x) (h+y),[t327 a (d+x) (h+y),t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t326 a (d+x) (h+y)⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift4 a x y t w d h
private lemma E_shift5 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 5 .shift) ⟨t,w,d,h⟩ =
 some ⟨t326 a (d+x) (h+y),[t328 a (d+x) (h+y),t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t327 a (d+x) (h+y)⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift5 a x y t w d h
private lemma E_shift6 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 6 .shift) ⟨t,w,d,h⟩ =
 some ⟨t327 a (d+x) (h+y),[t329 a (d+x) (h+y) d,t322 d h,t].foldr modelCantor w,0,t328 a (d+x) (h+y)⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift6 a x y t w d h
private lemma E_shift7 (a x y t w d h:M) :
 abstractModelEval ([.ax a x y]++List.replicate 7 .shift) ⟨t,w,d,h⟩ =
 some ⟨t328 a (d+x) (h+y),[t322 d h,t].foldr modelCantor w,0,t329 a (d+x) (h+y) d⟩ := by rw [abstractModelEval_eq]; exact modelAX_shift7 a x y t w d h
private lemma opaque_modelSupplyHead1_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 1 a d h) ⟨t,w,0,0⟩=some ⟨t323 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift2]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t325 a d h,t326 a d h,t327 a d h,t328 a d h,t329 a d h 0,t322 0 0] (t323 a d h) w 0 (t324 a d h)
private lemma opaque_modelSupplyHead2_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 2 a d h) ⟨t,w,0,0⟩=some ⟨t324 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift3]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t326 a d h,t327 a d h,t328 a d h,t329 a d h 0,t322 0 0] (t324 a d h) w 0 (t325 a d h)
private lemma opaque_modelSupplyHead3_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 3 a d h) ⟨t,w,0,0⟩=some ⟨t325 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift4]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t327 a d h,t328 a d h,t329 a d h 0,t322 0 0] (t325 a d h) w 0 (t326 a d h)
private lemma opaque_modelSupplyHead4_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 4 a d h) ⟨t,w,0,0⟩=some ⟨t326 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift5]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t328 a d h,t329 a d h 0,t322 0 0] (t326 a d h) w 0 (t327 a d h)
private lemma opaque_modelSupplyHead5_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 5 a d h) ⟨t,w,0,0⟩=some ⟨t327 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift6]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t329 a d h 0,t322 0 0] (t327 a d h) w 0 (t328 a d h)
private lemma opaque_modelSupplyHead6_total (a d h t w:M) :
 abstractModelEval (modelSupplyHead 6 a d h) ⟨t,w,0,0⟩=some ⟨t328 a d h,w,0,0⟩ := by
 rw [modelSupplyHead,abstractModelEval_append,E_discard]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift7]
 simp only [Option.bind_some,zero_add]
 simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,List.cons_append,List.nil_append] using
  E_pops [t322 0 0] (t328 a d h) w 0 (t329 a d h 0)

lemma modelSupplyHead1_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 1 a d h) ⟨t,w,0,0⟩=some ⟨t323 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead1_total a d h t w
lemma modelSupplyHead2_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 2 a d h) ⟨t,w,0,0⟩=some ⟨t324 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead2_total a d h t w
lemma modelSupplyHead3_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 3 a d h) ⟨t,w,0,0⟩=some ⟨t325 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead3_total a d h t w
lemma modelSupplyHead4_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 4 a d h) ⟨t,w,0,0⟩=some ⟨t326 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead4_total a d h t w
lemma modelSupplyHead5_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 5 a d h) ⟨t,w,0,0⟩=some ⟨t327 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead5_total a d h t w
lemma modelSupplyHead6_total (a d h t w:M) :
 modelCommandsEval (modelSupplyHead 6 a d h) ⟨t,w,0,0⟩=some ⟨t328 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_modelSupplyHead6_total a d h t w
end ZF209.ModelCommands
end

section
/-! unit: ModelGateRhoSupplyMacros (from ProofSources/ModelGateRhoSupplyMacros.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
private lemma E_discard_39554 (t w:M) : abstractModelEval modelDISCARD ⟨t,w,0,0⟩=some ⟨0,w,0,0⟩ := by rw [abstractModelEval_eq]; exact modelDISCARD_total t w
private lemma E_J (u w:M) : abstractModelEval (modelJ u) ⟨0,w,0,0⟩=some ⟨0,w,u,0⟩ := by rw [abstractModelEval_eq]; exact modelJ_total u w
private lemma E_pop (t x w d h:M) : abstractModelEval modelPOP ⟨t,modelCantor x w,d,h⟩=some ⟨t,w,0,x⟩ := by rw [abstractModelEval_eq]; exact modelPOP_pair t x w d h
private lemma E_pops_39554 (xs:List M) (t w d h:M) : abstractModelEval (modelPOPs (xs.length+1)) ⟨t,(xs++[0]).foldr modelCantor w,d,h⟩=some ⟨t,w,0,0⟩ := by rw [abstractModelEval_eq]; exact modelPOPs_clear xs t w d h
private lemma E_ax (a x y:M) (s:Store M) : abstractModelEval [.ax a x y] s=some ⟨gate a (s.d+x) (s.h+y),(heads a (s.d+x) (s.h+y) s.d s.h++[s.t]).foldr modelCantor s.w,0,0⟩ := by
 rw [abstractModelEval_eq]; rfl
private lemma E_shift8 (a x y t w d h:M) : abstractModelEval ([.ax a x y]++List.replicate 8 .shift) ⟨t,w,d,h⟩=some ⟨t329 a (d+x) (h+y) d,modelCantor t w,0,t322 d h⟩ := by
 rw [abstractModelEval_eq]; exact modelAX_shift8 a x y t w d h
noncomputable def modelSupplyGate (a d h:M) : List (Command M) := modelDISCARD++([.ax a d h]++modelPOPs 9)
noncomputable def modelSupplyRho (a d h u:M) : List (Command M) := modelDISCARD++(modelJ u++(([.ax a (t46 d u) h]++List.replicate 8 .shift)++modelPOP))
private lemma opaque_supplyGate (a d h t w:M) : abstractModelEval (modelSupplyGate a d h) ⟨t,w,0,0⟩=some ⟨gate a d h,w,0,0⟩ := by
 rw [modelSupplyGate,abstractModelEval_append,E_discard_39554]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_ax]
 simp only [Option.bind_some,zero_add]
 simpa only [heads,List.length_cons,List.length_nil,Nat.reduceAdd] using E_pops_39554 (heads a d h 0 0) (gate a d h) w 0 0
lemma modelSupplyGate_total (a d h t w:M) (had:a≠d) (hah:a≠h) : modelCommandsEval (modelSupplyGate a d h) ⟨t,w,0,0⟩=some ⟨t330 a d h,w,0,0⟩ := by
 rw [←abstractModelEval_eq,opaque_supplyGate]
 unfold gate
 rw [if_pos ⟨had,hah⟩]
private lemma opaque_supplyRho (a d h u t w:M) (hu:u≤d) : abstractModelEval (modelSupplyRho a d h u) ⟨t,w,0,0⟩=some ⟨t329 a d h u,w,0,0⟩ := by
 have he : u+t46 d u=d := p860 u d ((literalLe_order u d).mpr hu)
 rw [modelSupplyRho,abstractModelEval_append,E_discard_39554]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_J]
 simp only [Option.bind_some]
 rw [abstractModelEval_append,E_shift8]
 simp only [Option.bind_some,zero_add,he]
 exact E_pop (t329 a d h u) 0 w 0 (t322 u 0)
lemma modelSupplyRho_total (a d h u t w:M) (hu:u≤d) : modelCommandsEval (modelSupplyRho a d h u) ⟨t,w,0,0⟩=some ⟨t329 a d h u,w,0,0⟩ := by
 rw [←abstractModelEval_eq]; exact opaque_supplyRho a d h u t w hu
end ZF209.ModelCommands
end

section
/-! unit: ModelCAxiomCompilation (from ProofSources/ModelCAxiomCompilation.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem totalMacro_compilable (cs:List (Command M)) (n:M)
 (ht:∀t w:M,modelCommandsEval cs ⟨t,w,0,0⟩=some ⟨n,w,0,0⟩) : compilable n := by
 refine ⟨macroPointer cs 0,?_⟩
 intro t w
 let initial := cleanCfg (macroPointer cs 0) t w
 obtain ⟨out,hr,he⟩ := macro_history cs 0 ⟨t,w,0,0⟩ initial (modelListCons initial 0)
   (runHistory_singleton initial) (modelListHead_cons _ _)
 refine ⟨out,hr,Or.inr ?_⟩
 simpa only [ht t w,cleanCfg] using he
/-- Every exact C axiom, including nonstandard parameters, has a concrete
coded finite step-list and an internally coded execution history. -/
theorem modelCAxiom_compilable (n:M) (h:modelCAxiom n) : compilable n := by
 obtain ⟨a,d,b,u,hn⟩ := h
 rcases hn with h0|h1|h2|h3|h4|h5|h6|hr|hg
 · subst n; exact totalMacro_compilable modelDISCARD 0 modelDISCARD_total
 · subst n; exact totalMacro_compilable (modelSupplyHead 1 a d b) _ (modelSupplyHead1_total a d b)
 · subst n; exact totalMacro_compilable (modelSupplyHead 2 a d b) _ (modelSupplyHead2_total a d b)
 · subst n; exact totalMacro_compilable (modelSupplyHead 3 a d b) _ (modelSupplyHead3_total a d b)
 · subst n; exact totalMacro_compilable (modelSupplyHead 4 a d b) _ (modelSupplyHead4_total a d b)
 · subst n; exact totalMacro_compilable (modelSupplyHead 5 a d b) _ (modelSupplyHead5_total a d b)
 · subst n; exact totalMacro_compilable (modelSupplyHead 6 a d b) _ (modelSupplyHead6_total a d b)
 · obtain ⟨hu,rfl⟩ := hr
   exact totalMacro_compilable (modelSupplyRho a d b u) _ (fun t w=>modelSupplyRho_total a d b u t w hu)
 · obtain ⟨had,hah,rfl⟩ := hg
   exact totalMacro_compilable (modelSupplyGate a d b) _ (fun t w=>modelSupplyGate_total a d b t w had hah)
end ZF209.ModelCommands
end

section
/-! unit: ModelCommandRetarget (from ProofSources/ModelCommandRetarget.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Replace exactly the parsed command's continuation, without changing its fields. -/
noncomputable def retargetCommand (n tail:M) : M :=
 let a:=modelUnpairLeft n
 let b:=modelUnpairRight n
 if a=0 then modelCantor 0 tail
 else if a=1 then modelCantor 1 (modelCantor (modelUnpairLeft b) tail)
 else modelCantor a (modelCantor (modelUnpairLeft b)
  (modelCantor (modelUnpairLeft (modelUnpairRight b)) tail))
lemma retargetCommand_code (c:Command M) (old tail:M) :
 retargetCommand (commandCode c old) tail=commandCode c tail := by
 cases c with
 | shift => simp [retargetCommand,commandCode,modelUnpairLeft_pair,modelUnpairRight_pair]
 | mp x => simp [retargetCommand,commandCode,modelUnpairLeft_pair,modelUnpairRight_pair]
 | ax a x y =>
   have h0 : a+2≠(0:M) := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:M)<2) (le_add_self))
   have h1 : a+2≠(1:M) := ne_of_gt (lt_of_lt_of_le (by norm_num : (1:M)<2) (le_add_self))
   simp [retargetCommand,commandCode,modelUnpairLeft_pair,modelUnpairRight_pair,h0,h1]
def retargetGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)])) (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))))
lemma retargetGraph_eval (z n tail:M) : retargetGraph.val.Evalb ![z,n,tail] ↔ z=retargetCommand n tail := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 have hl (z n:M) : unpairLeftGraph.val.Evalb ![z,n] ↔ z=modelUnpairLeft n :=
  graphValue_spec unpairLeftGraph unpairLeftGraph_total z ![n]
 have hr (z n:M) : unpairRightGraph.val.Evalb ![z,n] ↔ z=modelUnpairRight n :=
  graphValue_spec unpairRightGraph unpairRightGraph_total z ![n]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [retargetGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,hv,
 Empty.eq_elim,hc,hl,hr]
 by_cases h0:modelUnpairLeft n=0
 · simp [retargetCommand,h0]
 · by_cases h1:modelUnpairLeft n=1
   · simp [retargetCommand,h0,h1]
   · simp [retargetCommand,h0,h1]
lemma retarget_defined : 𝚺ᴬ₁.DefinedFunction₂ (retargetCommand (M:=M)) retargetGraph := .mk (by
 intro v
 have hv:v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 exact retargetGraph_eval _ _ _)
instance retarget_definable : 𝚺ᴬ₁-Function₂ (retargetCommand (M:=M)) := retarget_defined.to_definable
end ZF209.ModelCommands
end

section
/-! unit: ModelCommandReverseStep (from ProofSources/ModelCommandReverseStep.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def reverseCommandStep (remaining accumulator:M) : M :=
 if remaining=0 then accumulator else retargetCommand (modelPredecessor remaining) accumulator+1
lemma reverseCommandStep_zero (accumulator:M) : reverseCommandStep 0 accumulator=accumulator := by
 simp [reverseCommandStep]
lemma reverseCommandStep_cons (c:Command M) (tail accumulator:M) :
 reverseCommandStep (commandCode c tail+1) accumulator=commandCode c accumulator+1 := by
 simp [reverseCommandStep,modelPredecessor_succ,retargetCommand_code]
def reverseCommandStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (predecessorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (retargetGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))))))
lemma reverseCommandStepGraph_eval (z remaining accumulator:M) :
 reverseCommandStepGraph.val.Evalb ![z,remaining,accumulator] ↔ z=reverseCommandStep remaining accumulator := by
 have hp (z n:M) : predecessorGraph.val.Evalb ![z,n] ↔ z=modelPredecessor n :=
  graphValue_spec predecessorGraph predecessorGraph_total z ![n]
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [reverseCommandStepGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',
 Matrix.empty_eq,hv,Empty.eq_elim,hp,retarget_defined.iff]
 by_cases h:remaining=0 <;> simp [reverseCommandStep,h]
lemma reverseCommandStep_defined : 𝚺ᴬ₁.DefinedFunction₂ (reverseCommandStep (M:=M)) reverseCommandStepGraph := .mk (by
 intro v
 have hv:v=![v 0,v 1,v 2] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  refine Fin.cases rfl (fun j=>?_) j
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]; exact reverseCommandStepGraph_eval _ _ _)
instance reverseCommandStep_definable : 𝚺ᴬ₁-Function₂ (reverseCommandStep (M:=M)) :=
 reverseCommandStep_defined.to_definable
end ZF209.ModelCommands
end


