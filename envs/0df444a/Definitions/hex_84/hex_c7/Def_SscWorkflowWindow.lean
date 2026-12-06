-- Prove2me | Definitions.hex_84.hex_c7.Def_SscWorkflowWindow
-- name    : SscWorkflowWindow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:01.921482+00:00
-- url     : https://prove2.me/theorems/84c709c2-055b-57a2-85db-bd0124ef4cbc
-- title:
--   Bound a machine call with input and output conversions
-- statement:
--   Composing conversions with a private machine preserves its exponential time factor and polynomial workspace.

import Definitions.hex_85.hex_19.Def_SscWorkflowBracket

namespace Ssc.StackCode.Workflow

open WordCode WordCode.Resources OAI.Algorithms.SubexponentialSAT

/-- Call a machine on the words prepared in its register bank, then return its results
to the caller. The exponential time factor does not enlarge the tape bound. -/
def window {v V} (e : Fin v ↪ Fin V) (before : Block V) (p : Routine (v+3)) (after_ : Block V) :=
  Bracket.routine before (place (bankMap e) p) after_

theorem windowRun {v V} (e : Fin v ↪ Fin V) (before : Block V) (p : Routine (v+3)) (after_ : Block V)
    (openP : Poly before) (closeP : Poly after_) (d : ℕ) : ∃ D : ℕ,
    ∀ {B W} (s : Store V) (post : Store v→Prop), 2≤B → Fits s B →
    (∀ H,B≤H → 2≤H → Fits (before.proc.result s ∘ e) H → ∃ (n : ℕ) (o : Store v),
      n≤H^d*2^W ∧ p.Returns (H^d) (ListRegisterProgram.wordStore (before.proc.result s ∘ e)) n (ListRegisterProgram.wordStore o) ∧ post o) →
    ∃ (n : ℕ) (o : Store v), n≤B^D*2^W ∧ (window e before p after_).Returns (B^D) (ListRegisterProgram.wordStore s) n
      (ListRegisterProgram.wordStore (after_.proc.result (Allocation.overlay e (before.proc.result s) o))) ∧ post o := by
  obtain ⟨a,op⟩ := Bracket.measure _ openP
  obtain ⟨f,cl⟩ := Bracket.measure _ closeP
  obtain ⟨D,ceiling⟩ := Bracket.exponent V a d d f
  refine ⟨D,?_⟩
  intro B W s post big fits call
  let H := Bracket.firstRoom B a
  let x := before.proc.result s
  have data := op B s big fits
  have large : 2≤H := by dsimp [H,Bracket.firstRoom]; omega
  have ok : Fits x H := fits_mono data.2 (by dsimp [H,Bracket.firstRoom]; omega)
  obtain ⟨t,o,cost,work,valid⟩ := call H (by dsimp [H,Bracket.firstRoom]; omega) large (fun j=>ok _)
  let z := Allocation.overlay e x o
  have tr := wordPlaced e p x o work
  have base := packedSize x ok
  have cap : (pack (ListRegisterProgram.wordStore x)).length+H^d≤Bracket.middleRoom V H d d := by
    unfold Bracket.middleRoom; omega
  have budget : t≤(H^d+1+H^d+3)*2^W := cost.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨n,hn,run⟩ := Bracket.run (a:=a) (d:=d) (e:=d) (f:=f) (W:=W) before _ after_ s z big fits
    data.1 (fun u b hb hu=>(cl b u hb hu).1) budget (widen _ tr cap)
  have enough := ceiling B big
  exact ⟨n,o,hn.trans (Nat.mul_le_mul_right _ enough),widen _ run enough,valid⟩

end Ssc.StackCode.Workflow


