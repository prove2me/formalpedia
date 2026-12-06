-- Prove2me | Definitions.hex_92.hex_53.Def_SscNewtonRebuildRun
-- name    : SscNewtonRebuildRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:47.871601+00:00
-- url     : https://prove2.me/theorems/9253707a-e8c1-5715-9bb5-6379b97ec185
-- title:
--   Correctness of the reconstruction loop
-- statement:
--   Processing the stored pivots in reverse order gives exactly the packed coefficients in ascending degree.

import Definitions.hex_43.hex_41.Def_SscNewtonRebuild
import Definitions.hex_4b.hex_57.Def_SscDividedRows
import Definitions.hex_fc.hex_a5.Def_SscHornerArithmetic

namespace Ssc.D1.NewtonRebuild

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram Pointwise

private theorem headStep {v} (b : Block v) (i : Fin v) (h : i∉b.writes) (s : Store v)
    (x : Bool) (xs : List Bool) (at_ : s i=x::xs) :
    (times i b h).proc.result s=(times i b h).proc.result (b.proc.result (Function.update s i xs)) :=
  (Proc.repeat_step i b.proc (b.frame _ h) s x xs at_).1

attribute [local irreducible] NewtonRebuild.step

theorem fold {v A R d w} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params (algebra ops (d+1)) (words enc))
    (read : A→R) (ring : ops.Correct read) (injective : Function.Injective read)
    (rs : List (A×A)) (q : List A) (s : Store (v+32)) (marks : List Bool) (cfg : Config K params d w s)
    (source : s (publicPort v 7)=rs.flatMap (DividedSweep.pairBytes enc))
    (value : s (publicPort v 6)=words enc (NewtonTable.dense ops.zero (d+1) q))
    (count : s (publicPort v 8)=marks) (length : marks.length=rs.length) :
    (rounds K).proc.result s (publicPort v 6)=words enc (NewtonTable.dense ops.zero (d+1)
      (rs.foldl (fun cs r=>ops.newtonStep r.2 r.1 cs) q)) := by
  let frame_ := (step K).frame (publicPort v 8) (free K 8 (by decide))
  induction rs generalizing s marks q with
  | nil =>
    have empty : marks=[] := List.length_eq_zero_iff.mp (by simpa using length)
    have e : (rounds K).proc.result s=s := (Proc.repeat_empty _ _ frame_ s (count.trans empty)).1
    rw [e]; exact value
  | cons r rs ih =>
    cases marks with
    | nil => simp at length
    | cons b bs =>
      let a := Function.update s (publicPort v 8) bs
      let t := (step K).proc.result a
      have same (j : Reg) (h : j≠8) : a (publicPort v j)=s (publicPort v j) := Function.update_of_ne ((publicPort v).injective.ne h) _ _
      have en : Agrees K.settings (a ∘ internal v) params := by
        intro j hj
        change Function.update s (publicPort v 8) bs (internal v j)=_
        rw [Function.update_of_ne (ip j 8)]
        exact cfg.env j hj
      have ready : Config K params d w a := ⟨en,(congrArg List.length (same 3 (by decide))).trans cfg.field,
        (congrArg List.length (same 4 (by decide))).trans cfg.size,(congrArg List.length (same 0 (by decide))).trans cfg.capacity⟩
      have point := onPivot K params ops enc fixed valid (NewtonTable.dense ops.zero _ q) r.1 r.2 (rs.flatMap (DividedSweep.pairBytes enc)) a
        ready ((same 6 (by decide)).trans value) ((same 7 (by decide)).trans (by simpa [DividedSweep.pairBytes,List.append_assoc] using source))
      have result := point.1
      rw [NewtonTable.updated ops read ring injective] at result
      have cnt : t (publicPort v 8)=bs := (frame_ a).trans (Function.update_self ..)
      have go : (rounds K).proc.result s=(rounds K).proc.result t := headStep (step K) _ (free K 8 (by decide)) s b bs count
      rw [go]
      exact ih _ t bs (configured ready) point.2 result cnt (by simpa using length)

theorem correct {v A R d w} [CommRing R] (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K params (algebra ops (d+1)) (words enc)) (read : A→R) (ring : ops.Correct read) (injective : Function.Injective read)
    (rs : List (A×A)) (s : Store (v+32)) (cfg : Config K params d w s)
    (source : s (publicPort v 7)=rs.flatMap (DividedSweep.pairBytes enc)) (length : rs.length=d+1) :
    (rebuild K).proc.result s (publicPort v 6)=(NewtonTable.rebuild ops id rs).flatMap enc := by
  let t := (program K init).proc.result s
  let view := s ∘ publicPort v
  have before : Represents K params s view := ⟨fun _=>rfl,cfg.env⟩
  have run : HornerTrace.Reaches (algebra ops (d+1)) (words enc) view init (fun t=>t 6=List.replicate ((d+1)*w) false ∧ t 8=view 4) := by
    refine HornerTrace.bits (List.replicate ((d+1)*w) false) ?_ ?_
    · exact congrArg (fun n=>List.replicate n false) cfg.capacity
    refine HornerTrace.bits (view 4) ?_ ?_
    · simp (disch := decide) [BinaryWord.copy,Function.update_of_ne]
    apply HornerTrace.stop; simp (disch := decide) [Function.update_of_ne]
  obtain ⟨u,tr,a,b⟩ := run
  have actual := WordPlan.sound K params _ _ valid before tr
  have keep (j : Reg) (h₁ : j≠6) (h₂ : j≠8) : t (publicPort v j)=s (publicPort v j) :=
    (program K init).frame _ (by simp [modified,init,dest,h₁,h₂]) s
  have ready : Config K params d w t := ⟨actual.settings,(congrArg List.length (keep 3 (by decide) (by decide))).trans cfg.field,
    (congrArg List.length (keep 4 (by decide) (by decide))).trans cfg.size,(congrArg List.length (keep 0 (by decide) (by decide))).trans cfg.capacity⟩
  have initValue : t (publicPort v 6)=words enc (NewtonTable.dense ops.zero (d+1) []) := by
    rw [NewtonTable.emptyDense,HornerRun.zerosPacked _ _ _ _ zero]
    exact (actual.visible 6).trans a
  let coeffs := NewtonTable.rebuild ops id rs
  have out : (rounds K).proc.result t (publicPort v 6)=words enc (NewtonTable.dense ops.zero (d+1) coeffs) :=
    fold K params ops enc fixed valid read ring injective rs [] t (s (publicPort v 4)) ready ((keep 7 (by decide) (by decide)).trans source)
      initValue ((actual.visible 8).trans b) (cfg.size.trans length.symm)
  exact out.trans (NewtonTable.denseOutput ops.zero enc coeffs ((NewtonTable.lengthRebuilt ops id rs).trans length))

end Ssc.D1.NewtonRebuild


