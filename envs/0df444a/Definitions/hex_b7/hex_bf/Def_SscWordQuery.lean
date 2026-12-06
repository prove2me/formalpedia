-- Prove2me | Definitions.hex_b7.hex_bf.Def_SscWordQuery
-- name    : SscWordQuery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:08.276716+00:00
-- url     : https://prove2.me/theorems/b7bf5226-bd89-435e-8b40-4aa8cb2b26bc
-- title:
--   Composition of quantified tape queries
-- statement:
--   Pass a query to a physical subroutine, retain its input and write its Boolean answer.

import Definitions.hex_a6.hex_db.Def_SscQuantifiedScan

namespace Ssc.WordQuery

open D1 WordCode WordFunction WordRecords Resources TapeTask

variable {f g : State→State} (F : Columns f) (G : Columns g) (P : Program)
def around := sequence (transform F) (sequence P (transform G))

theorem wrap (d : ℕ) : ∃e,∀{B fee} (s t : State),2≤B → 0<fee → Fits s B →
    (∀H,B≤H → Fits (f s) H → Executes P d H fee (f s) t ∧ Fits t H) →
    Executes (around F G P) e B fee s (g t) := by
  obtain ⟨k,bnd⟩ := NetworkCall.fieldsBound F
  obtain ⟨a,enter⟩ := transformRun F
  obtain ⟨b,leave⟩ := transformRun G
  obtain ⟨j,rest⟩ := sequenceRun P (transform G) d b
  obtain ⟨e,all_⟩ := sequenceRun (transform F) (sequence P (transform G)) a j
  refine ⟨(k+2)*(e+2),?_⟩
  intro B fee s t big pos fit guest
  let H := B^(k+2)
  obtain ⟨low,wide⟩ := NetworkCall.space (k:=k) big
  change B^k+2≤H at low;change B≤H at wide
  have high := big.trans wide
  have sf := fits_mono fit wide
  have mid := fits_mono (bnd B s big fit) (by omega : B^k≤H)
  obtain ⟨body,tf⟩ := guest H wide mid
  have tr := all_ high sf mid (enter H s high sf) (rest high mid tf body (leave H t high tf))
  apply rescale
  apply charge tr (by omega)
  have paid := Nat.mul_le_mul_right fee ((by decide : 4≤2^2).trans (Nat.pow_le_pow_left high 2))
  change 1+(fee+1)≤H^2*fee;omega

variable (w : List Bool→ℕ) (W : Number (fun s : State=>w (s 0)))

theorem scan (P : Program) (d : ℕ) : ∃e,∀{B fee : ℕ} (ctx : List Bool) (a : ℕ→List Bool),
    2≤B → ctx.length≤B → 0<fee → (∀j≤2^(w ctx),(a j).length≤B) →
    (∀H,B≤H → w ctx≤H → ∀j<2^(w ctx), Executes P d H fee
      (threeWords ctx (AssignmentTask.cursor (w ctx) j) (a j)) (threeWords ctx (AssignmentTask.cursor (w ctx) j) (a (j+1)))) →
    Executes (QuantifiedScan.program w W P) e B (2^(w ctx)*fee) (threeWords ctx [] (a 0)) (threeWords ctx [] (a (2^(w ctx)))) := by
  obtain ⟨k,bnd⟩ := outputBound W
  obtain ⟨e,run⟩ := QuantifiedScan.run w W P d
  refine ⟨(k+2)*e,?_⟩
  intro B fee ctx a big fit pos acc guest
  let H := B^(k+2)
  obtain ⟨low,wide⟩ := NetworkCall.space (k:=k) big
  change B^k+2≤H at low; change B≤H at wide
  have width := bnd B (threeWords ctx [] []) big (RecursiveDriver.fit3 fit (Nat.zero_le _) (Nat.zero_le _))
  change (natWord (w ctx)).length≤B^k at width
  rw [lengthNat] at width
  have fits : w ctx≤H := by omega
  exact rescale (run ctx a (big.trans wide) (fit.trans wide) fits pos (fun j h=>(acc j h).trans wide) (guest H wide fits))

variable (p : List Bool→List Bool→Bool) (Q : Truth (fun s : State=>p (s 0) (s 1)))
def existsStep (s : State) := threeWords (s 0) (s 1) [BinaryMagnitude.top (s 2) || p (s 0) (s 1)]
def existsCode : Columns (existsStep p) := arguments (argument 0) (argument 1) (SetMask.disj (BinaryMagnitude.front (argument 2)) Q)
def existsProgram := QuantifiedScan.program w W (transform (existsCode p Q))

theorem existsRun : ∃e,∀{B : ℕ} (ctx : List Bool),2≤B → ctx.length≤B →
    Executes (existsProgram w W p Q) e B (2^(w ctx)) (threeWords ctx [] [false])
      (threeWords ctx [] [QuantifiedScan.seen (p ctx) (w ctx) false (2^(w ctx))]) := by
  obtain ⟨d,step⟩ := transformRun (existsCode p Q)
  obtain ⟨e,fold⟩ := scan w W (transform (existsCode p Q)) d
  refine ⟨e,?_⟩
  intro B ctx big fit
  let a (j : ℕ) := [QuantifiedScan.seen (p ctx) (w ctx) false j]
  have h := fold (fee:=1) ctx a big fit (by decide) (fun j _=>by simp [a];omega) (by
    intro H hB hW j hj
    let cur := AssignmentTask.cursor (w ctx) j
    have c : cur.length=w ctx := ChunkChoice.width .. 
    have room : Fits (threeWords ctx cur (a j)) H := RecursiveDriver.fit3 (fit.trans hB) (c.le.trans hW) (by simp [a];omega)
    exact step H _ (big.trans hB) room)
  rw [Nat.mul_one,show a 0=[false] from rfl] at h
  exact h

end Ssc.WordQuery


