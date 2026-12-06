-- Prove2me | Definitions.hex_94.hex_82.Def_SscPortGatherBounds
-- name    : SscPortGatherBounds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:51.336917+00:00
-- url     : https://prove2.me/theorems/9482be23-da00-5733-8a49-5b64849f6e31
-- title:
--   Resources for reading a vertex's ports
-- statement:
--   Reading the port list has polynomial instruction cost, and all returned words fit the original register bound.

import Definitions.hex_cd.hex_64.Def_SscPortGather

namespace Ssc.D1.PortGather

open WordCode WordCode.Block WordCode.Resources

private theorem prepPoly : Poly prepare := poly_seq (Allocation.polynomial indexSlots PackedNat.polynomial)
  (poly_seq (assign_poly _ _) (poly_seq (times_poly 5 (Block.tail 6) (by decide) (tail_poly _) (tail_stable _)) poly_skip))

private theorem prepStable : Stable prepare := growth_seq (Allocation.growth indexSlots PackedNat.stable)
  (growth_seq (assign_stable _ _) (growth_seq (times_stable 5 (Block.tail 6) (by decide) (tail_stable _)) stable_skip))

theorem polynomial : Poly program := by
  have b : Poly body := poly_seq prepPoly (WordArithmetic.selectPoly _ _ (fun x=>push_poly _ x))
  have growth : Growth body 1 := growth_seq prepStable (WordArithmetic.selectGrowth _ _ (fun x=>push_growth _ x))
  have startP : Poly start := poly_seq (clear_poly _) (Allocation.polynomial headerSlots PackedNat.polynomial)
  exact poly_seq startP (poly_seq (times_poly 4 body (by decide) b growth) (poly_seq (clear_poly _) (move_poly _ _ _)))

private theorem emitBound (s : Store 8) {n} (fit : Fits s n) (space : (s 7).length<n) : Fits (emitBit.proc.result s) n := by
  cases h : s 6 with
  | nil =>
    change Fits ((WordArithmetic.select 6 (push 7)).proc.result s) n
    simp only [WordArithmetic.select,branch,Proc.branch_result,Proc.choose,h]
    apply fits_update fit 7; simp; omega
  | cons x xs =>
    rw [show emitBit.proc.result s=(push (7:Fin 8) x).proc.result s by
      exact WordArithmetic.selectRun _ _ s x xs h]
    exact fits_update fit 7 _ (by simp; omega)

theorem stable : Stable program := by
  intro n s hn fit
  let a := start.proc.result s
  have init : Fits a n := growth_seq (clear_stable (7:Fin 8)) (Allocation.growth headerSlots PackedNat.stable) n s hn fit
  let room := fun t : Store 8=>Fits t n ∧ (t 7).length+(t 4).length≤n
  have ae : a 7=[] := ((field headerSlots).frame 7 (by decide) ((clear 7).proc.result s)).trans (by simp [clear])
  have ready : room a := ⟨init,by simp [ae]; exact init 4⟩
  have step (t : Store 8) (b : Bool) (bs : List Bool) (count : t 4=b::bs) (fits : room t) :
      room (body.proc.result (Function.update t 4 bs)) := by
    let z := Function.update t (4:Fin 8) bs
    let y := prepare.proc.result z
    obtain ⟨ok,left⟩ := fits
    simp only [count,List.length_cons] at left
    have z7 : z 7=t 7 := by simp (disch := decide) [z,Function.update_of_ne]
    have y7 : y 7=t 7 := (prepare.frame 7 (by decide) z).trans z7
    have small : Fits y n := prepStable n z hn (fits_update ok 4 bs (by omega))
    have bound := emitBound y small (by rw [y7]; omega)
    obtain ⟨_,_,keep,rev⟩ := bodyRun z
    have c : body.proc.result z 4=bs := keep.trans (Function.update_self ..)
    refine ⟨bound,?_⟩
    change (body.proc.result z 7).length+(body.proc.result z 4).length≤n
    rw [rev,c,z7]; simp; omega
  have last := eachCount 4 body (by decide) room step a ready
  exact reverse_stable (7:Fin 8) 2 (by decide) n _ hn last.1

end Ssc.D1.PortGather


