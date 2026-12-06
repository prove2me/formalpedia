-- Prove2me | Definitions.hex_c9.hex_25.Def_SscModulusInput
-- name    : SscModulusInput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:16.323685+00:00
-- url     : https://prove2.me/theorems/c92532f1-8d30-52e8-ad11-c959a0fb643d
-- title:
--   Modulus selection on original inputs
-- statement:
--   Read the scale from the original contraction input and run the polynomial-time modulus selector.

import Definitions.hex_ba.hex_7d.Def_SscModulusParameters
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout

namespace Ssc.D1.ModulusInput

open WordCode WordCode.Block WordCode.Resources

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] ModulusParameters.choose

def header : UnaryReader.Slots 66 := ⟨0,1,2,by decide,by decide,by decide⟩
def readScale : Block 66 := Block.unary 0 1 2
def program (C : ℕ) : Block 66 := series [readScale,assign 0 1,(ModulusParameters.choose C).code]

theorem polynomial (C : ℕ) : Poly (program C) :=
  poly_seq (unary_poly _ _ _ (by decide) (by decide) (by decide))
    (poly_seq (assign_poly _ _) (poly_seq (ModulusParameters.choose C).polynomial poly_skip))

theorem value (C : ℕ) (I : Input) (s : Store 66) (raw : s 0=(encode I).flatMap symbolBits) :
    let e := extensionDegree C I.s
    (program C).proc.result s 0=ModulusSelection.selectWord (List.replicate e false) (List.replicate (2^e) true) := by
  obtain ⟨rest,h⟩ : ∃y : List Symbol,encode I=Ssc.unary I.s++y := by
    simp only [encode,encodePortNetwork,List.append_assoc]
    exact ⟨_,rfl⟩
  have before : s header.src=UnaryReader.encoded I.s (rest.flatMap symbolBits) := by
    rw [show header.src=0 from rfl,raw,h,List.flatMap_append]; rfl
  let r := readScale.proc.result s
  have read_ := (UnaryReader.read header s I.s (rest.flatMap symbolBits) before).1
  have span : r 1=List.replicate I.s true := by
    change (UnaryReader.program header).result s 1=_
    rw [read_]; simp (disch := decide) [UnaryReader.frame,header,Function.update_of_ne]
  let a := (assign (0:Fin 66) 1).proc.result r
  let exposed := a ∘ WordProcedure.visible 6 60
  have scale : (exposed 0).length=I.s := by
    change ((assign (0:Fin 66) 1).proc.result r 0).length=_
    simp [assign,span]
  have result := (congrFun ((ModulusParameters.choose C).result a) 0).trans (ModulusParameters.selected C exposed)
  change (program C).proc.result s 0=ModulusSelection.selectWord
    (List.replicate (extensionDegree C (exposed 0).length) false) (List.replicate (2^extensionDegree C (exposed 0).length) true) at result
  rwa [scale] at result

end Ssc.D1.ModulusInput


