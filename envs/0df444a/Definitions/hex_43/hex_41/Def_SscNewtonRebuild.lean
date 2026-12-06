-- Prove2me | Definitions.hex_43.hex_41.Def_SscNewtonRebuild
-- name    : SscNewtonRebuild
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:01.124306+00:00
-- url     : https://prove2.me/theorems/434162a7-be64-5e0c-9b27-3d05b1738c9f
-- title:
--   Compiled reconstruction of the coefficient vector
-- statement:
--   A counted word program updates the packed coefficient vector from each saved interpolation pivot.

import Definitions.hex_2d.hex_45.Def_SscNewtonVector
import Definitions.hex_7d.hex_d6.Def_SscHornerTrace

namespace Ssc.D1.NewtonRebuild

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram Pointwise HornerWords

def entries : List Cmd := [.bits BinaryWord.take 9 7 3,.bits BinaryWord.drop 10 7 3,.bits BinaryWord.take 13 10 3,
  .bits BinaryWord.broadcast 14 9 4,.ring .mul 15 14 6,.bits BinaryWord.cat 11 13 6,.bits BinaryWord.take 11 11 0,
  .ring .sub 17 11 15]

def core {v} (K : Kernel v) := LocalOutput.run (HornerProgram.trim v) (program K entries)

def consume : Cmd := .bits BinaryWord.drop 7 7 3
def pop {v} (K : Kernel v) := seq (call K consume) (call K consume)
def step {v} (K : Kernel v) := seq (core K) (pop K)

theorem corePublic {v} (K : Kernel v) (j : Reg) : publicPort v j∈(core K).writes ↔
    j∈entries.map dest ∨ j=17 ∨ j=6 ∨ j=22 ∨ j=23 := by
  rw [core,LocalOutput.writes,LocalOutput.touched,HornerProgram.cropWrites]
  change _∈(program K entries).writes∪{publicPort v 17,publicPort v 6,publicPort v 22,publicPort v 23} ↔ _
  simp only [Finset.mem_union,WordPlan.modified,Finset.mem_insert,Finset.mem_singleton,pp]

theorem coreSettings {v} (K : Kernel v) (j : Fin v) (h : j∈K.settings) : internal v j∉(core K).writes := by
  rw [core,LocalOutput.writes,LocalOutput.touched,HornerProgram.cropWrites]
  change _∉(program K entries).writes∪{publicPort v 17,publicPort v 6,publicPort v 22,publicPort v 23}
  simp [WordPlan.settingsSafe K entries j h]

theorem free {v} (K : Kernel v) (j : Reg) (ok : j∈([0,3,4,8]:List Reg)) : publicPort v j∉(step K).writes := by
  simp only [step,pop,seq,Finset.mem_union,corePublic,callWrites]
  revert j; decide

theorem paramFree {v} (K : Kernel v) (i : Fin v) (ok : i∈K.settings) : internal v i∉(step K).writes := by
  simp [step,pop,seq,coreSettings K i ok,callSafe K consume i ok]

def rounds {v} (K : Kernel v) := times (publicPort v 8) (step K) (free K 8 (by decide))

def init : List Cmd := [.bits BinaryWord.zeros 6 0 0,.bits BinaryWord.copy 8 4 4]
def rebuild {v} (K : Kernel v) := seq (program K init) (rounds K)

theorem stable {v} (K : Kernel v) : Stable (step K) :=
  let small := HornerProgram.bitStable K BinaryWord.drop 7 7 3 (growth_seq WordChunk.stable (assign_stable _ _))
  growth_seq (LocalOutput.bounded _ _ (show publicPort v 0∉(program K entries).writes by rw [modified]; decide)) (growth_seq small small)

theorem polynomial {v} (K : Kernel v) : Poly (rebuild K) :=
  poly_seq (WordPlan.polynomial _ _) (times_poly _ _ (free K 8 (by decide)) (poly_seq (LocalOutput.polynomial _ _ (WordPlan.polynomial _ _))
    (poly_seq (callPoly _ _) (callPoly _ _))) (stable K))

theorem trace {A d w} (ops : RingCode A) (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w)
    (t a : A) (v : Vector A (d+1)) (tail : List Bool) (s : View)
    (field : (s 3).length=w) (n : (s 4).length=d+1) (cap : (s 0).length=(d+1)*w)
    (old : s 6=words enc v) (source : s 7=enc t++(enc a++tail)) :
    HornerTrace.Reaches (algebra ops (d+1)) (words enc) s entries
      (fun u=>u 17=words enc (NewtonTable.update ops t a v)) := by
  refine HornerTrace.bits (enc t) ?_ ?_
  · change WordChunk.padded (s 3).length (s 7)=_
    rw [field,source,←fixed t,WordChunk.readPrefix]
  refine HornerTrace.bits (enc a++tail) ?_ ?_
  · simp (disch := decide) only [BinaryWord.drop,Function.update_of_ne,source,field,←fixed t]
    simp
  refine HornerTrace.bits (enc a) ?_ ?_
  · simp (disch := decide) only [BinaryWord.take,Function.update_self,Function.update_of_ne,field,←fixed a]
    exact WordChunk.readPrefix _ _
  refine HornerTrace.bits (words enc (Vector.replicate (d+1) t)) ?_ ?_
  · simp (disch := decide) only [BinaryWord.broadcast,Function.update_self,Function.update_of_ne,n]
    exact constWord enc t
  refine HornerTrace.ringOp (Vector.replicate (d+1) t) v (by simp) ?_ ?_
  · simp (disch := decide) [Function.update_of_ne,old]
  refine HornerTrace.bits (enc a++words enc v) ?_ ?_
  · simp (disch := decide) [BinaryWord.cat,Function.update_of_ne,old]
  refine HornerTrace.bits (words enc (shifted a v)) ?_ ?_
  · simp (disch := decide) only [BinaryWord.take,Function.update_self,Function.update_of_ne,cap]
    exact shiftWord enc fixed a v
  refine HornerTrace.ringOp (shifted a v) (arrayOp ops.mul (Vector.replicate _ t) v) (by simp) ?_ ?_
  · simp (disch := decide) [Function.update_of_ne,algebra,act]
  exact HornerTrace.stop (by simp [act,algebra,NewtonTable.update])

structure Config {v} (K : Kernel v) (params : Store v) (d w : ℕ) (s : Store (v+32)) : Prop where
  env : Agrees K.settings (s ∘ internal v) params
  field : (s (publicPort v 3)).length=w
  size : (s (publicPort v 4)).length=d+1
  capacity : (s (publicPort v 0)).length=(d+1)*w

theorem configured {v d w} {K : Kernel v} {params : Store v} {s} (cfg : Config K params d w s) :
    Config K params d w ((step K).proc.result s) := by
  have keep (i : Reg) (h : i∈([0,3,4,8]:List Reg)) := (step K).frame (publicPort v i) (free K i h) s
  exact ⟨fun i hi=>((step K).frame _ (paramFree K i hi) s).trans (cfg.env i hi),
    (congrArg List.length (keep _ (by decide))).trans cfg.field,(congrArg List.length (keep _ (by decide))).trans cfg.size,
    (congrArg List.length (keep _ (by decide))).trans cfg.capacity⟩

theorem onPivot {v A d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params (algebra ops (d+1)) (words enc))
    (u : Vector A (d+1)) (t a : A) (tail : List Bool) (s : Store (v+32)) (cfg : Config K params d w s)
    (acc : s (publicPort v 6)=words enc u) (src : s (publicPort v 7)=enc t++(enc a++tail)) :
    let z := (step K).proc.result s
    z (publicPort v 6)=words enc (NewtonTable.update ops t a u) ∧ z (publicPort v 7)=tail := by
  let view := s ∘ publicPort v
  obtain ⟨done_,tr,out⟩ := trace ops enc fixed t a u tail view cfg.field cfg.size cfg.capacity acc src
  let rep : Represents K params s view := ⟨fun _=>rfl,cfg.env⟩
  have native := sound K params _ _ valid rep tr
  let expected := words enc (NewtonTable.update ops t a u)
  have value : (program K entries).proc.result s (publicPort v 17)=expected := (native.visible _).trans out
  let mid := (core K).proc.result s
  have clipped := LocalOutput.output (HornerProgram.trim v) (program K entries) s
  change mid (publicPort v 6)=WordChunk.padded ((program K entries).proc.result s (publicPort v 0)).length
      ((program K entries).proc.result s (publicPort v 17)) at clipped
  have cap := (program K entries).frame (publicPort v 0) (by rw [modified]; decide) s
  rw [cap,cfg.capacity,value,←show expected.length=(d+1)*w from Pointwise.length enc fixed _] at clipped
  have output : mid (publicPort v 6)=expected := clipped.trans (by simpa using WordChunk.readPrefix expected [])
  have same (i : Reg) (h : i=3 ∨ i=7) : mid (publicPort v i)=s (publicPort v i) :=
    (core K).frame _ (by rw [corePublic]; rcases h with rfl|rfl <;> decide) s
  have input : Represents K params mid (mid ∘ publicPort v) :=
    ⟨fun _=>rfl,fun i hi=>((core K).frame _ (coreSettings K i hi) s).trans (cfg.env i hi)⟩
  have popped := runOne K params _ _ valid input (One.bits BinaryWord.drop 7 7 3)
  have again := runOne K params _ _ valid popped (One.bits BinaryWord.drop 7 7 3)
  constructor
  · exact (again.visible 6).trans ((Function.update_of_ne (by decide : (6:Reg)≠7) _ _).trans
      ((Function.update_of_ne (by decide : (6:Reg)≠7) _ _).trans output))
  · have r := again.visible 7
    change (step K).proc.result s (publicPort v 7)=_ at r
    simp (disch := decide) only [Function.update_self,Function.update_of_ne,BinaryWord.drop,Function.comp_apply] at r
    rw [same 7 (Or.inr rfl),same 3 (Or.inl rfl),cfg.field,src] at r
    have cut : (enc t++(enc a++tail)).drop w=enc a++tail := by rw [←fixed t]; simp
    rw [cut,←fixed a] at r
    simpa using r

end Ssc.D1.NewtonRebuild


