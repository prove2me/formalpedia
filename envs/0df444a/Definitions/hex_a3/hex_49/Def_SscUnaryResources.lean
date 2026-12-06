-- Prove2me | Definitions.hex_a3.hex_49.Def_SscUnaryResources
-- name    : SscUnaryResources
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:54.896342+00:00
-- url     : https://prove2.me/theorems/a349a49b-18da-5f2b-a39a-661de743f814
-- title:
--   Resource bounds for parsing words
-- statement:
--   The unary reader terminates in polynomial time and preserves a common length bound on all words, including malformed input.

import Definitions.hex_2b.hex_f0.Def_SscLoopResources

namespace Ssc.WordCode.Resources

open Ssc.D1.UnaryReader

theorem growth_mono {v} {b : Block v} {g k : ℕ} (h : Growth b g) (le : g≤k) : Growth b k :=
  fun n s hn hs => fits_mono (h n s hn hs) (Nat.add_le_add_left le n)

private def readerBody {v} (p : Slots v) : Block v :=
  Block.seq (Block.tail p.src) (Block.branch p.src (Block.clear p.flag)
    (Block.seq (Block.tail p.src) (Block.push p.dst true))
    (Block.seq (Block.tail p.src) (Block.clear p.flag)))

private theorem readerGrowth {v} (p : Slots v) : Growth (readerBody p) 1 := by
  unfold readerBody
  apply growth_seq (k:=1) (tail_stable p.src)
  apply branch_growth
  · exact growth_mono (clear_stable _) (by decide)
  · exact growth_seq (tail_stable p.src) (push_growth p.dst true)
  · exact growth_mono (growth_seq (tail_stable p.src) (clear_stable p.flag)) (by decide)

theorem unary_poly {v} (a b c : Fin v) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Poly (Block.unary a b c ab ac bc) := by
  let p : Slots v := ⟨a,b,c,ab,ac,bc⟩
  have one : Poly (readerBody p) :=
    poly_seq (tail_poly _) (branch_poly _ (clear_poly _)
      (poly_seq (tail_poly _) (push_poly _ _)) (poly_seq (tail_poly _) (clear_poly _)))
  have rep := poly_while c (readerBody p) (measure p) (decreases p) 1 2 one (readerGrowth p)
    (by intro n s hn hs; exact (Nat.add_le_add (hs a) (hs c)).trans_eq (two_mul n).symm)
  let initBlock := Block.seq (Block.clear b) (Block.seq (Block.clear c) (Block.push c true))
  have first : Poly initBlock := poly_seq (clear_poly _) (poly_seq (clear_poly _) (push_poly _ _))
  obtain ⟨f,hf⟩ := first
  obtain ⟨g,hg⟩ := rep
  let lim := Bound.add f (.const 2)
  refine ⟨.add f (g.substitute lim),?_⟩
  intro n s hn hs
  obtain ⟨t1,fit⟩ := hf n s hn hs
  obtain ⟨t2,size⟩ := hg (f.eval n+2) (initBlock.proc.result s) (by omega) (fits_mono fit (by omega))
  change initBlock.proc.bound s+(loop p).bound (initBlock.proc.result s)≤f.eval n+(g.substitute lim).eval n ∧
    Fits ((loop p).result (initBlock.proc.result s)) (f.eval n+(g.substitute lim).eval n)
  rw [Bound.evaluated]
  exact ⟨Nat.add_le_add t1 t2,fits_mono size (by change _≤f.eval n+g.eval (f.eval n+2); omega)⟩

private def room {v} (p : Slots v) (n : ℕ) (s : Store v) :=
  Fits s n ∧ (s p.src).length+(s p.dst).length≤n

private theorem roomStep {v} (p : Slots v) (n : ℕ) (s : Store v) (h : room p n s) :
    room p n ((step p).result s) := by
  obtain ⟨hf,hs⟩ := h
  have sum : (((step p).result s) p.src).length+(((step p).result s) p.dst).length≤n := by
    cases hw : s p.src with
    | nil => simpa [step,Proc.choose,hw,p.sf,p.df,p.sd,p.sd.symm] using hs
    | cons x xs =>
      cases xs with
      | nil => simp [step,Proc.choose,hw,p.sf,p.df,p.sd,p.sd.symm] at hs ⊢; omega
      | cons y ys => cases y <;> simp [step,Proc.choose,hw,p.sf,p.df,p.sd,p.sd.symm] at hs ⊢ <;> omega
  refine ⟨?_,sum⟩
  intro j
  by_cases a : j=p.src
  · subst j; omega
  by_cases b : j=p.dst
  · subst j; omega
  by_cases c : j=p.flag
  · subst j
    have k := hf p.flag
    cases hw : s p.src with
    | nil => simp [step,Proc.choose,hw]
    | cons x xs => cases xs with
      | nil => simp [step,Proc.choose,hw]
      | cons y ys => cases y <;> simp [step,Proc.choose,hw,p.sf.symm,p.df.symm,k]
  · have fr : Proc.Preserves (step p) j :=
      Proc.keeps_then (Proc.keeps_tail a) (Proc.keeps_branch (Proc.keeps_clear c)
        (Proc.keeps_then (Proc.keeps_tail a) (Proc.keeps_push b true))
        (Proc.keeps_then (Proc.keeps_tail a) (Proc.keeps_clear c)))
    rw [fr s]; exact hf j

private theorem roomLoop {v} (p : Slots v) (n fuel : ℕ) (s : Store v) (h : room p n s) :
    room p n (Proc.loopResult p.flag (step p) fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    simp only [Proc.loopResult]
    split
    · exact h
    · exact ih _ (roomStep p n s h)

theorem unary_stable {v} (a b c : Fin v) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Stable (Block.unary a b c ab ac bc) := by
  intro n s hn hs
  let p : Slots v := ⟨a,b,c,ab,ac,bc⟩
  let start := (init p).result s
  have ready : room p n start := by
    constructor
    · simp only [start,init,Proc.seq_result,Proc.clear_result,Proc.push_result,Function.update_self] 
      exact fits_update (fits_update (fits_update hs _ _ (by simp)) _ _ (by simp)) _ _ (by simp; omega)
    · simpa [start,init,p,ac,ab,bc] using hs a
  exact (roomLoop p n (measure p start) start ready).1

theorem drain_poly {v} (i : Fin v) (a b : Block v) (ha : i∉a.writes) (hb : i∉b.writes) {g : ℕ}
    (pa : Poly a) (pb : Poly b) (ga : Growth a g) (gb : Growth b g) : Poly (Block.drainPairs i a b ha hb) := by
  let body := Block.readPair i a b
  have dec (s : Store v) (ne_ : s i≠[]) : (body.proc.result s i).length<(s i).length := by
    cases h : s i with
    | nil => exact (ne_ h).elim
    | cons x xs => cases x <;> simp [body,Block.readPair,Block.branch,Block.seq,Block.tail,h,Proc.choose,a.frame i ha _,b.frame i hb _]
  exact poly_while i body (fun s=>(s i).length) dec g 1 (pair_poly i pa pb) (pair_growth i ga gb)
    (fun n s _ fit=>by simpa using fit i)

end Ssc.WordCode.Resources


