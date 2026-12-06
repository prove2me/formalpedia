-- Prove2me | Definitions.hex_b7.hex_4a.Def_SscRootControl
-- name    : SscRootControl
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:36.267837+00:00
-- url     : https://prove2.me/theorems/b74ab38a-e124-56f0-86fe-672dfd2f94be
-- title:
--   Initialization and output projection
-- statement:
--   Initialize the compiled root from the original four-symbol input and extract the requested coefficients.

import Definitions.hex_0f.hex_ae.Def_SscNodeFrame
import Definitions.hex_89.hex_5c.Def_SscRootParameters
import Definitions.hex_7f.hex_a9.Def_SscRootDirectory
import Definitions.hex_e4.hex_48.Def_SscRootOutput

namespace Ssc.D1.RootControl

open WordCode WordFunction WordProcedure WordRecords NodeStore

set_option maxRecDepth 8000
set_option maxHeartbeats 700000

def sampleOp (C : ℕ) : Operation 66 1 := operation (ModulusParameters.settings C) (Fin.castAddEmb 5) 3
  (fun s=>natWord (2^extensionDegree C (s 0).length)) (fun s=>(ModulusParameters.parameters C s).2)

def threshold (switch scale edges : ℕ) := if scale≤switch then edges else leafThreshold scale (NodeDimensions.logScale scale)

def thresholdWord {n s m} (switch : ℕ) (S : @Number n s) (M : Number m) :
    Number (fun z=>threshold switch (s z) (m z)) := by
  let log := NodeDimensions.log S
  let root : Number (fun z=>(NodeDimensions.logScale (s z)).sqrt) :=
    (one (checked UnaryArithmetic.squareRoot) log).convert (fun z=>by change natWord (natWord (NodeDimensions.logScale (s z))).length.sqrt=_; rw [lengthNat])
  let ceil := quotient (PlacementArithmetic.predWord (plus S root)) root
  apply (whenTrue (leTest S (constant switch)) M ceil).convert
  intro z
  simp only [threshold,leafThreshold,Nat.ceilDiv_eq_add_pred_div,decide_eq_true_eq]
  split <;> rfl

def config (C switch : ℕ) (raw : Word) : Parameters :=
  let s := (RootDirectory.field raw 1).length
  let p := (RootDirectory.field raw 2).length
  let l := (RootDirectory.field raw 3).length
  let e := (RootDirectory.field raw 6).length
  ⟨RootParameters.selected C s,l,s,threshold switch s e,2^extensionDegree C s,p,raw⟩

def startNode (raw : Word) : NodeFrame.Node := ⟨RootDirectory.directory raw,0,(RootDirectory.field raw 2).length⟩

private def seven {n} {a b c d e f g : Store n→Word} (A : Routine a) (B : Routine b) (C : Routine c) (D : Routine d)
    (E : Routine e) (F : Routine f) (G : Routine g) : Routine (fun z=>packed (![a z,b z,c z,d z,e z,f z,g z] : Store 7)) := by
  let args := Inputs.cons A <| Inputs.cons B <| Inputs.cons C <| Inputs.cons D <| Inputs.cons E <| Inputs.cons F <| Inputs.cons G Inputs.nil
  apply (args.apply (packStore 7)).convert
  intro z; apply congrArg (@packed 7); funext i; fin_cases i <;> rfl

private theorem readMod (C : ℕ) (w : Word) : (RootParameters.modulus C).eval ![w]=RootParameters.selected C w.length := rfl
private theorem readPoints (C : ℕ) (w : Word) : (sampleOp C).eval ![w]=natWord (2^extensionDegree C w.length) := rfl

private def modulusWord {n f} (C : ℕ) (F : @Number n f) : Routine (fun z=>RootParameters.selected C (f z)) :=
  (one (checked (RootParameters.modulus C)) F).convert (fun z=>(readMod C (natWord (f z))).trans
    (congrArg (RootParameters.selected C) (lengthNat (f z))))

private def pointsWord {n f} (C : ℕ) (F : @Number n f) : Number (fun z=>2^extensionDegree C (f z)) :=
  (one (checked (sampleOp C)) F).convert (fun z=>(readPoints C (natWord (f z))).trans
    (congrArg (fun n=>natWord (2^extensionDegree C n)) (lengthNat (f z))))

section
attribute [local irreducible] packed RootDirectory.field RootDirectory.getField RootParameters.selected modulusWord pointsWord thresholdWord
private def numberField (j : Fin 12) : Number (fun z : Store 1=>(RootDirectory.field (z 0) j).length) :=
  size (RootDirectory.getField j (argument (0:Fin 1)))

noncomputable def parameters (C switch : ℕ) : Routine (fun z : Store 1=>packed (config C switch (z 0)).fields) := by
  let out := seven (modulusWord C (numberField 1)) (numberField 3) (numberField 1)
    (thresholdWord switch (numberField 1) (numberField 6)) (pointsWord C (numberField 1))
    (numberField 2) (argument (0:Fin 1))
  apply out.convert
  intro z
  rfl
end

noncomputable def start : Routine (fun z : Store 1=>ReturnStack.state 0 (packed (NodeFrame.initial (startNode (z 0)))) []) := by
  let X := FrameExpr.argument (0:Fin 1)
  let dir := FrameExpr.ofRoutine (RootDirectory.assemble X.code)
  let p := FrameExpr.ofRoutine (size (RootDirectory.getField 2 X.code))
  let work := ReturnStack.encoded 0 (NodeLoop.fresh dir (FrameExpr.number 0) p) (FrameExpr.literal [])
  exact work.code

def projection : Operation 11 11 where
  input := Function.Embedding.refl _
  output := 5
  body := Repack.program
  eval s := Repack.program.proc.result s 5
  polynomial := Repack.polynomial
  correct _ := rfl

def projArgs (params raw : Word) : Store 11 :=
  let p := (PackingPair.index 5 params).length
  let deg := (PackingPair.index 0 params).length
  let ell := (PackingPair.index 1 params).length
  ![ReturnStack.body raw,natWord (deg*p),natWord p,natWord p,natWord ell,[],[],[],[],[],[]]

def output (params raw : Word) := projection.eval (projArgs params raw)

private def extract {n} {y w p l : Store n→Word} (Y : Routine y) (W : Routine w) (P : Routine p) (L : Routine l) :
    Routine (fun z=>projection.eval (![y z,w z,p z,p z,l z,[],[],[],[],[],[]]:Store 11)) := by
  let nil : Routine (fun _ : Store n=>([]:Word)) := literal []
  let args := Inputs.cons Y <| Inputs.cons W <| Inputs.cons P <| Inputs.cons P <| Inputs.cons L <| Inputs.cons nil <|
    Inputs.cons nil <| Inputs.cons nil <| Inputs.cons nil <| Inputs.cons nil <| Inputs.cons nil Inputs.nil
  apply (args.apply (checked projection)).convert
  intro z; apply congrArg projection.eval; funext i; fin_cases i <;> rfl

noncomputable def finish : Routine (fun z : Store 2=>output (z 0) (z 1)) := by
  let ctx := argument (0:Fin 2)
  let ret := (ReturnStack.payload (FrameExpr.argument (1:Fin 2))).code
  let p := size (selectWord ctx (constant 5))
  let deg := size (selectWord ctx (constant 0))
  let ell := size (selectWord ctx (constant 1))
  exact extract ret (times deg p) p ell

theorem rawHeader (I : Input) :
    let raw := (encode I).flatMap symbolBits
    (RootDirectory.field raw 2).length=I.prec ∧ (RootDirectory.field raw 3).length=I.ell := by
  let s := initial 11 (![(encode I).flatMap symbolBits] : Store 1)
  have eq := RootInput.headerResult s I.s I.prec I.ell I.left I.right I.edges _ (RootInput.original I)
  have out (j : Fin 12) : RootDirectory.field ((encode I).flatMap symbolBits) j=
      RootInput.fields s I.s I.prec I.ell I.left I.right I.edges (OriginalRows.stream (RootInput.leftRows I) (OriginalRows.stream (RootInput.rightRows I) [])) j := congrFun eq j
  exact ⟨(congrArg List.length (out 2)).trans List.length_replicate,(congrArg List.length (out 3)).trans List.length_replicate⟩

theorem configured (C switch : ℕ) (I : Input) :
    config C switch ((encode I).flatMap symbolBits)=
      ⟨RootParameters.selected C I.s,I.ell,I.s,threshold switch I.s I.edges,2^extensionDegree C I.s,I.prec,(encode I).flatMap symbolBits⟩ := by
  have h := RootDirectory.fields I
  simp only [config,h.2.1,h.2.2.2.2,(rawHeader I).1,(rawHeader I).2]

theorem initialized (I : Input) : startNode ((encode I).flatMap symbolBits)=⟨RootDirectory.original I,0,I.prec⟩ := by
  simp only [startNode,RootDirectory.result,(rawHeader I).1]

private theorem strideAt (c r : Word) : (projArgs c r 1).length=(PackingPair.index 0 c).length*(PackingPair.index 5 c).length := lengthNat _
private theorem precAt (c r : Word) : (projArgs c r 2).length=(PackingPair.index 5 c).length := lengthNat _
private theorem targetAt (c r : Word) : (projArgs c r 3).length=(PackingPair.index 5 c).length := lengthNat _
private theorem levelsAt (c r : Word) : (projArgs c r 4).length=(PackingPair.index 1 c).length := lengthNat _

theorem projected {d k p} (x : Parameters) (a : SampleBlock d k p) (dim : x.modulus.length=d+1)
    (levels : x.levels=k+1) (prec : x.initial=p) :
    output (packed x.fields) (ReturnStack.state 3 ((TapeCodec.block d k p).write a) [])=RootOutput.bits a := by
  let s := projArgs (packed x.fields) (ReturnStack.state 3 ((TapeCodec.block d k p).write a) [])
  have P : PackingPair.index 5 (packed x.fields)=natWord x.initial := PackingScore.atIndex x.fields (5:Fin 7)
  have W : PackingPair.index 0 (packed x.fields)=x.modulus := PackingScore.atIndex x.fields (0:Fin 7)
  have L : PackingPair.index 1 (packed x.fields)=natWord x.levels := PackingScore.atIndex x.fields (1:Fin 7)
  have raw : s 0=(TapeCodec.block d k p).write a++[] := by
    change ReturnStack.body (ReturnStack.state 3 _ [])=_; rw [List.append_nil]; exact (ReturnStack.readState ..).2.1
  have pval : (PackingPair.index 5 (packed x.fields)).length=p := (congrArg List.length P).trans ((lengthNat _).trans prec)
  have wval : (PackingPair.index 0 (packed x.fields)).length=d+1 := (congrArg List.length W).trans dim
  have ell : (PackingPair.index 1 (packed x.fields)).length=k+1 := (congrArg List.length L).trans ((lengthNat _).trans levels)
  have stride : (s 1).length=(d+1)*p := (strideAt ..).trans (congrArg₂ Nat.mul wval pval)
  exact (RootOutput.extract a s [] raw stride ((precAt ..).trans pval) ((targetAt ..).trans pval) ((levelsAt ..).trans ell)).2

end Ssc.D1.RootControl


