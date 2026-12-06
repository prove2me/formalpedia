-- Prove2me | Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
-- name    : SscCoefficientMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:37.372872+00:00
-- url     : https://prove2.me/theorems/9ed4d2d9-e436-5c15-b374-630313954ffe
-- title:
--   Composing the two quotient layers
-- statement:
--   One fixed kernel operates on the two-variable coefficient ring with precision, dimensions and monic coefficients in its parameter registers.

import Definitions.hex_fc.hex_a5.Def_SscHornerArithmetic
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.CoefficientMachine

open WordCode WordRing CoefficientProgram

def quotient {v} (K : Kernel v) := HornerProgram.kernel (Pointwise.kernel K)

def join {v} (child : Store v) (localWords : Fin 32→List Bool) : Store (v+32) := Fin.addCases child localWords

@[simp] theorem joinInternal {v} (child : Store v) (slots) (i : Fin v) : join child slots (internal v i)=child i := by
  change Fin.addCases (motive:=fun _=>List Bool) child slots (Fin.castAdd 32 i)=child i
  simp

@[simp] theorem joinLocal {v} (child : Store v) (slots) (i : Fin 32) : join child slots (localPort v i)=slots i := by
  change Fin.addCases (motive:=fun _=>List Bool) child slots (Fin.natAdd v i)=slots i
  simp

@[simp] theorem childView {v} (child : Store v) (slots) : join child slots ∘ internal v=child := by
  funext j; exact joinInternal _ _ _

def metadata (width count : ℕ) (low : List Bool) (j : Fin 32) : List Bool :=
  if j=3 then List.replicate width false else if j=4 then List.replicate count false else if j=5 then low else []

def install {v} (base : Store v) (w m : ℕ) (low : List Bool) : Store ((v+32)+32) :=
  join (join base (metadata w m [])) (metadata w m low)

@[simp] theorem joinPublic {v} (child : Store v) (slots) (i : WordPlan.Reg) :
    join child slots (WordPlan.publicPort v i)=slots (Fin.castAdd 8 i) := joinLocal _ _ _

theorem correct {v A d w} (K : Kernel v) (base : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K base ops enc) (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (low : Vector A (d+1)) :
    Implements (quotient K) (install base w (d+1) (Pointwise.words enc low)) (ops.quotient low) (Pointwise.words enc) := by
  apply HornerRun.implements _ _ _ _ fixed zero
  · simp only [install,childView]
    apply Pointwise.implements
    · simpa only [childView] using valid
    · exact fixed
    · simp [metadata]
    · simp (disch := decide) [metadata]
  · simp (disch := decide) [install,metadata]
  · simp (disch := decide) [install,metadata]
  · simp (disch := decide) [install,metadata]

def tower := quotient (quotient WordRing.residues)

def base (p : ℕ) (d : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :=
  install (fun _ : Fin 11=>[]) p (d+1) (Pointwise.words (TapeCodec.residue p).write low)

def parameters (d k p : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :=
  let inner := (RingCode.residues p).quotient low
  let enc := Pointwise.words (TapeCodec.residue p).write
  install (base p d low) ((d+1)*p) (k+1) (Pointwise.words enc (Vector.replicate (k+1) inner.zero))

end Ssc.D1.CoefficientMachine


