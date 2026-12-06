-- Prove2me | Definitions.hex_a6.hex_db.Def_SscQuantifiedScan
-- name    : SscQuantifiedScan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:40.181721+00:00
-- url     : https://prove2.me/theorems/a6dbb4d5-268f-5cf7-a9c2-789acbfa9bed
-- title:
--   Scanning a binary quantifier on tape
-- statement:
--   Iterate over the bounded word space while retaining a single Boolean accumulator.

import Definitions.hex_76.hex_0e.Def_SscCoverScan

namespace Ssc.QuantifiedScan

open D1 WordCode WordFunction WordRecords Resources TapeTask CoverQueryTask

variable (w : List Bool→ℕ) (W : Number (fun s : State=>w (s 0)))
def first (s : State) := threeWords (s 0) (framed (zeros (w (s 0))) (s 2)) []
def firstCode : Columns (first w) :=
  arguments (argument 0) (framedWord (BinaryMagnitude.pad (literal []) W) (argument 2)) (literal [])
def program (P : Program) := sequence (transform (firstCode w W)) (sequence (loop (MaskFold.body P)) (transform CoverScan.lastCode))

theorem boundary (ctx a : List Bool) : first w (threeWords ctx [] a)=AssignmentTask.state ctx (w ctx) 0 a [] := by
  simp only [first,threeWords,Matrix.cons_val_zero,Matrix.cons_val_two,zeroCursor,AssignmentTask.state];rfl

theorem run (P : Program) (d : ℕ) : ∃e,∀{B fee : ℕ} (ctx : List Bool) (a : ℕ→List Bool),
    2≤B → ctx.length≤B → w ctx≤B → 0<fee → (∀j≤2^(w ctx),(a j).length≤B) →
    (∀j<2^(w ctx), Executes P d B fee (threeWords ctx (AssignmentTask.cursor (w ctx) j) (a j))
      (threeWords ctx (AssignmentTask.cursor (w ctx) j) (a (j+1)))) →
    Executes (program w W P) e B (2^(w ctx)*fee) (threeWords ctx [] (a 0)) (threeWords ctx [] (a (2^(w ctx)))) := by
  obtain ⟨t,scan⟩ := MaskFold.run P d
  obtain ⟨v,enter⟩ := transformRun (firstCode w W)
  obtain ⟨k,leave⟩ := transformRun CoverScan.lastCode
  obtain ⟨u,second⟩ := sequenceRun (loop (MaskFold.body P)) (transform CoverScan.lastCode) t k
  obtain ⟨e,join⟩ := sequenceRun (transform (firstCode w W)) (sequence (loop (MaskFold.body P)) (transform CoverScan.lastCode)) v u
  refine ⟨4*(e+2),?_⟩
  intro B fee ctx a big fit len positive acc next
  let width_ := w ctx
  let H := B^4
  have room : 3*B+1≤H := by
    have cube : 8≤B^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
    have h := Nat.mul_le_mul_right B cube;change _≤B^4;rw [pow_succ];omega
  have wide : B≤H := by omega
  have hi := big.trans wide
  have frames (j : ℕ) (hj : j≤2^width_) : Fits (AssignmentTask.state ctx width_ j (a j) []) H := by
    apply RecursiveDriver.fit3 (fit.trans wide) _ (Nat.zero_le _)
    rw [DirectoryBudget.frameLength,AssignmentTask.cursor,ChunkChoice.width]
    have cap := acc j hj
    change 2*width_+1+(a j).length≤H;change width_≤B at len;omega
  let start := threeWords ctx [] (a 0)
  have zero : 0≤2^width_ := Nat.zero_le _
  have sf : Fits start H := RecursiveDriver.fit3 (fit.trans wide) (Nat.zero_le _) ((acc 0 zero).trans wide)
  have en := enter H start hi sf
  rw [show first w start=AssignmentTask.state ctx width_ 0 (a 0) [] from boundary w ctx (a 0)] at en
  have run_ := scan ctx a hi positive (fit.trans wide) (fun j hj=>by have cap := acc j hj; change width_≤B at len;omega)
    (fun j hj=>liftBase (next j hj) wide)
  have end_ := leave H _ hi (frames (2^width_) le_rfl)
  have final_ (o : List Bool) : CoverScan.last (AssignmentTask.state ctx width_ (2^width_) o [])=threeWords ctx [] o := by
    simp only [CoverScan.last,AssignmentTask.state,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).2]
  rw [final_] at end_
  have actual := join hi sf (frames 0 zero) en (second hi (frames 0 zero) (frames _ le_rfl) run_ end_)
  apply rescale
  apply charge actual (by omega)
  have pow4 : 4≤H^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left hi 2)
  have paid := Nat.mul_le_mul_right (2^width_*fee) pow4
  have gt := Nat.mul_pos (Nat.two_pow_pos width_) positive
  change 1+(2^width_*fee+1)≤H^2*(2^width_*fee)
  omega

def seen (pred : List Bool→Bool) (width : ℕ) (seed : Bool) : ℕ→Bool
  | 0 => seed
  | j+1 => seen pred width seed j || pred (AssignmentTask.cursor width j)

theorem existsWord (pred : List Bool→Bool) (d : ℕ) : seen pred d false (2^d)=true ↔ ∃v : List Bool,v.length=d ∧ pred v=true := by
  have loop (j : ℕ) : seen pred d false j=true ↔ ∃i<j,pred (AssignmentTask.cursor d i)=true := by
    induction j with
    | zero => simp [seen]
    | succ j ih =>
      rw [seen,Bool.or_eq_true,ih]
      constructor
      · rintro (⟨i,h,p⟩|p)
        · exact ⟨i,by omega,p⟩
        · exact ⟨j,by omega,p⟩
      · rintro ⟨i,h,p⟩;by_cases same : i=j
        · exact Or.inr (same ▸ p)
        · exact Or.inl ⟨i,by omega,p⟩
  rw [loop]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨_,ChunkChoice.width ..,h⟩
  · rintro ⟨v,len,h⟩
    have small : bitsValue v<2^d := by rw [←len];exact WordCounter.below v
    refine ⟨_,small,?_⟩
    have eq : AssignmentTask.cursor d (bitsValue v)=v := by
      rw [AssignmentTask.cursor,Nat.mod_eq_of_lt small]
      exact ChunkChoice.equalWord _ _ ((ChunkChoice.width ..).trans len.symm) (ChunkChoice.decode _ _ small)
    rwa [eq]

end Ssc.QuantifiedScan


