-- Prove2me | Definitions.hex_c8.hex_c0.Def_SscRootInput
-- name    : SscRootInput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:56.276308+00:00
-- url     : https://prove2.me/theorems/c8c0a053-d971-560c-a33b-83136dd9e309
-- title:
--   Root graph header
-- statement:
--   The original encoded graph separates into six unary dimensions and the two ordered vertex streams. The header routine recovers all six.

import Definitions.hex_5d.hex_45.Def_SscOriginalRows

namespace Ssc.D1.RootInput

open WordCode WordCode.WordProcedure OriginalRows

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def descriptors {α : Type} {e : ℕ} (vs : List α) (ports : α → List (Fin e)) (desc : α → List Bool) :=
  vs.map (fun i => ((ports i).map Fin.val,desc i))

theorem vertices {α : Type} {e : ℕ} (vs : List α) (ports : α → List (Fin e)) (desc : α → List Bool)
    (tail : List Bool) : (vs.flatMap (fun i => encodeTensorVertex (ports i) (desc i))).flatMap symbolBits++tail
      =stream (descriptors vs ports desc) tail := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.append_assoc,ih]
    exact fromOriginal (ports v) (desc v) _

def leftRows (I : D1.Input) := descriptors (List.finRange I.left) I.leftPort I.leftDescription
def rightRows (I : D1.Input) := descriptors (List.finRange I.right) I.rightPort I.rightDescription

def headerWord (s p k l r e : ℕ) (tail : List Bool) :=
  UnaryReader.encoded s (UnaryReader.encoded p (UnaryReader.encoded k
    (UnaryReader.encoded l (UnaryReader.encoded r (UnaryReader.encoded e tail)))))

theorem original (I : D1.Input) : (D1.encode I).flatMap symbolBits=
    headerWord I.s I.prec I.ell I.left I.right I.edges (stream (leftRows I) (stream (rightRows I) [])) := by
  have last := vertices (List.finRange I.right) I.rightPort I.rightDescription []
  rw [List.append_nil] at last
  simp only [D1.encode,encodePortNetwork,List.flatMap_append,List.append_assoc,last]
  rw [vertices]
  rfl

def grab (dst : Fin 12) : Command 12 27 := sequence [
  call (ExternalFields.valueOp.place (Fin.castAddEmb 24)) dst ![0],
  call (ExternalFields.restOp.place (Fin.castAddEmb 24)) 0 ![0]]

theorem grabField (dst : Fin 12) (ne : (0:Fin 12)≠dst) (n : ℕ) (tail : List Bool) (s : Store 12)
    (input : s 0=UnaryReader.encoded n tail) :
    (grab dst).eval s=Function.update (Function.update s dst (List.replicate n true)) 0 tail := by
  have pair := ExternalFields.split n tail
  simp (disch := assumption) [grab,Operation.place,ExternalFields.valueOp,ExternalFields.restOp,
    Function.update_of_ne,ne,input,pair.1,pair.2]

def header : Command 12 27 := sequence [copyTo 7 0,grab 1,grab 2,grab 3,grab 4,grab 5,grab 6]

def fields (t : Store 12) (s p k l r e : ℕ) (tail : List Bool) : Store 12 :=
  ![tail,List.replicate s true,List.replicate p true,List.replicate k true,List.replicate l true,
    List.replicate r true,List.replicate e true,t 0,t 8,t 9,t 10,t 11]

theorem headerResult (t : Store 12) (s p k l r e : ℕ) (tail : List Bool)
    (raw : t 0=headerWord s p k l r e tail) : header.eval t=fields t s p k l r e tail := by
  simp only [header,seq_cons,seq_nil,copyTo_eval]
  unfold headerWord at raw
  rw [grabField 1 (by decide) s _ _ (by simpa [Function.update_of_ne (by decide : (0:Fin 12)≠7)] using raw)]
  rw [grabField 2 (by decide) p _ _ (Function.update_self ..)]
  rw [grabField 3 (by decide) k _ _ (Function.update_self ..)]
  rw [grabField 4 (by decide) l _ _ (Function.update_self ..)]
  rw [grabField 5 (by decide) r _ _ (Function.update_self ..)]
  rw [grabField 6 (by decide) e _ _ (Function.update_self ..)]
  funext j; fin_cases j <;> simp (disch := decide) [fields,Function.update_of_ne]

end Ssc.D1.RootInput


