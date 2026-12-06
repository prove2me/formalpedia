-- Prove2me | Definitions.hex_bb.hex_57.Def_SscChunkResources
-- name    : SscChunkResources
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:34.762744+00:00
-- url     : https://prove2.me/theorems/bb574638-3de6-5575-a9d1-e7afca80d29c
-- title:
--   Polynomial resource bounds for fixed-width appends
-- statement:
--   A loop may extend its live buffer by a read-only word width at each iteration.

import Definitions.hex_2b.hex_f0.Def_SscLoopResources

namespace Ssc.WordCode.Resources

/-- An iteration can append a whole fixed-width field. Its width stays in a protected
register and need only be polynomial in the original input size. -/
def ChunkGrowth {v} (b : Block v) (w : Fin v) := ∀ n s, 2≤n → Fits s n →
  Fits (b.proc.result s) (n+(s w).length)

private theorem measuredCount {v} (i : Fin v) (b : Block v) (safe : i∉b.writes)
    {f : Bound} (cost : ∀ n s, 2≤n → Fits s n → b.proc.bound s≤f.eval n)
    (w : Fin v) (sep : w≠i) (keeps : Proc.Preserves b.proc w) (growth : ChunkGrowth b w)
    (xs : List Bool) (s : Store v) (start width peak : ℕ) (ctrl : s i=xs)
    (field : (s w).length=width) (big : 2≤start) (fit : Fits s start) (budget : start+width*xs.length≤peak) :
    let rep := Block.times i b safe
    rep.proc.bound s≤(f.eval peak+5)*xs.length+3 ∧ Fits (rep.proc.result s) peak := by
  dsimp only
  induction xs generalizing s start with
  | nil =>
    obtain ⟨end_,used⟩ := Proc.repeat_empty i b.proc (b.frame i safe) s ctrl
    change (Block.times i b safe).proc.result s=s at end_
    change (Block.times i b safe).proc.bound s=3 at used
    rw [end_,used]; exact ⟨by simp,fits_mono fit (by simpa using budget)⟩
  | cons x xs ih =>
    let a := Function.update s i xs
    let t := b.proc.result a
    have cnt : t i=xs := (b.frame i safe a).trans (by simp [a])
    have width_ : (a w).length=width := by simpa [a,Function.update_of_ne sep] using field
    have newWidth : (t w).length=width := (congrArg List.length (keeps a)).trans width_
    have room := fit i
    rw [ctrl,List.length_cons] at room
    have af : Fits a start := fits_update fit i xs (by omega)
    have next : Fits t (start+width) := by simpa only [width_] using growth start a big af
    simp only [List.length_cons,Nat.mul_succ] at budget
    obtain ⟨ct,ft⟩ := ih t (start+width) cnt newWidth (by omega) next (by omega)
    have paid := cost peak a (by omega) (fits_mono af (by omega))
    have part := Proc.repeat_step i b.proc (b.frame i safe) s x xs ctrl
    change (Block.times i b safe).proc.result s=(Block.times i b safe).proc.result t ∧
      (Block.times i b safe).proc.bound s=b.proc.bound a+5+(Block.times i b safe).proc.bound t at part
    rw [part.1,part.2,List.length_cons,Nat.mul_succ]
    exact ⟨by omega,ft⟩

theorem poly_count_chunks {v} (i : Fin v) (b : Block v) (safe : i∉b.writes)
    (w : Fin v) (sep : w≠i) (keeps : Proc.Preserves b.proc w) (p : Poly b) (growth : ChunkGrowth b w) :
    Poly (Block.times i b safe) := by
  obtain ⟨f,hf⟩ := p
  let peak := Bound.add .size (.mul .size .size)
  let elapsed := Bound.mul (.add (f.substitute peak) (.const 5)) .size
  refine ⟨.add peak (.add elapsed (.const 3)),?_⟩
  intro n s hn hs
  have hw := hs w
  have hi := hs i
  have cap : n+(s w).length*(s i).length≤peak.eval n := Nat.add_le_add_left (Nat.mul_le_mul hw hi) _
  obtain ⟨used,fit⟩ := measuredCount i b safe (f:=f) (fun n s greater fits => (hf n s greater fits).1)
    w sep keeps growth (s i) s n (s w).length (peak.eval n) rfl rfl hn hs cap
  have cost : elapsed.eval n=(f.eval (peak.eval n)+5)*n := by simp [elapsed,Bound.eval]
  have scale := Nat.mul_le_mul_left (f.eval (peak.eval n)+5) hi
  change _≤peak.eval n+(elapsed.eval n+3) ∧ Fits _ (peak.eval n+(elapsed.eval n+3))
  exact ⟨by rw [cost]; omega,fits_mono fit (by omega)⟩

end Ssc.WordCode.Resources


