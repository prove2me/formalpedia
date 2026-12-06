-- Prove2me | Definitions.hex_ff.hex_1a.Def_SscTowerFunction
-- name    : SscTowerFunction
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:31.189636+00:00
-- url     : https://prove2.me/theorems/ff1a9cf1-a8ec-56e5-8a07-55dbd8f10258
-- title:
--   Uniform finite-ring arithmetic
-- statement:
--   Apply a compiled tower addition, subtraction or multiplication to encoded coordinates and recover its abstract result.

import Definitions.hex_df.hex_86.Def_SscCoefficientWires
import Definitions.hex_bb.hex_69.Def_SscWordArguments
import Definitions.hex_18.hex_3a.Def_SscWordNumbers

namespace Ssc.D1.TowerFunction

open WordCode WordCode.WordProcedure WordCode.WordFunction WordRing CoefficientMachine

def configure (j : Fin 12) := exportWord (n:=3) (t:=14)
  (WordProcedure.Command.onVisible (w:=0) TowerWords.program TowerWords.polynomial) (WordSequence.port 12 j)

def config (w : List Bool) (p e : ℕ) (j : Fin 12) := (configure j).eval ![w,natWord p,natWord e]

theorem ready (w : List Bool) (p e : ℕ) : TowerWords.Ready w p e (config w p e) := by
  let s := initial 14 (![w,natWord p,natWord e] : Store 3)
  have result := TowerWords.run s
  have a : (s ∘ WordSequence.port 12) 0=w := rfl
  have b : ((s ∘ WordSequence.port 12) 1).length=p := lengthNat _
  have c : ((s ∘ WordSequence.port 12) 2).length=e := lengthNat _
  change TowerWords.Ready ((s ∘ WordSequence.port 12) 0) ((s ∘ WordSequence.port 12) 1).length ((s ∘ WordSequence.port 12) 2).length (config w p e) at result
  rwa [a,b,c] at result

def bank (w : List Bool) (p ell : ℕ) (x y : List Bool) (i : Fin 139) :=
  if i=tower.left then x else if i=tower.right then y else
    match Wiring.lookup i CoefficientWires.table with
    | none => []
    | some j => config w p ell j

def primitive (op : Op) : Operation 139 139 where
  input := Function.Embedding.refl _
  output := tower.output
  body := tower.code op
  eval s := (tower.code op).proc.result s tower.output
  polynomial := tower.time op
  correct _ := rfl

def applyWord (op : Op) (w : List Bool) (p ell : ℕ) (x y : List Bool) := (primitive op).eval (bank w p ell x y)

variable {n : ℕ} {w x y : Store n→List Bool} {p ell : Store n→ℕ}

def call (op : Op) (W : Routine w) (P : Number p) (E : Number ell) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>applyWord op (w s) (p s) (ell s) (x s) (y s)) := by
  let lane (i : Fin 139) : Routine (fun s=>bank (w s) (p s) (ell s) (x s) (y s) i) := by
    by_cases l : i=tower.left
    · exact X.convert (fun s=>by simp [bank,l])
    by_cases r : i=tower.right
    · exact Y.convert (fun s=>by simp [bank,l,r,tower.separate.symm])
    cases h : Wiring.lookup i CoefficientWires.table with
    | none => exact (literal []).convert (fun s=>by simp [bank,l,r,h])
    | some j => exact (three (checked (configure j)) W P E).convert (fun s=>by simp [bank,l,r,h,config])
  exact compose (checked (primitive op)) lane

def Sound := ∀ (d k p : ℕ) (low : Vector (ZMod (2^p)) (d+1)),
  Implements tower (parameters d k p low) (RingCode.tower (t:=k) p low) (TapeCodec.block d k p).write

theorem applied (sound : Sound) (op : Op) (d k p : ℕ) (w : Fin (d+1)→Bool)
    (x y : SampleBlock d k (p+1)) :
    let enc := (TapeCodec.block d k (p+1)).write
    let low := RingCode.bitVector (p:=p+1) w
    applyWord op (List.ofFn w) (p+1) (k+1) (enc x) (enc y)=enc (act (RingCode.tower (t:=k) (p+1) low) op x y) := by
  dsimp only
  let r := config (List.ofFn w) (p+1) (k+1)
  let enc := (TapeCodec.block d k (p+1)).write
  let s := bank (List.ofFn w) (p+1) (k+1) (enc x) (enc y)
  have apart : ∀ (i : Fin 139) (j : Fin 12),Wiring.lookup i CoefficientWires.table=some j→i≠tower.left ∧ i≠tower.right := by
    intro i j h; constructor <;> rintro rfl <;> change none=some j at h <;> contradiction
  have installed (i j) (atPort : Wiring.lookup i CoefficientWires.table=some j) : s i=r j := by
    obtain ⟨l,h⟩ := apart i j atPort; simp [s,bank,r,l,h,atPort]
  exact sound d k (p+1) _ op x y s (CoefficientWires.correct w r s (ready ..) installed)
    (by simp [s,bank,enc]) (by simp [s,bank,enc,tower.separate.symm])

end Ssc.D1.TowerFunction


