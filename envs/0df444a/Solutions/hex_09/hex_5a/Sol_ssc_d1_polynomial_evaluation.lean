-- Prove2me | solution 1 for ssc_d1_polynomial_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:35.282621+00:00
-- url     : https://prove2.me/submissions/c251094e-9f47-41d6-8958-aac0faa922f4

import Definitions.hex_ac.hex_18.Def_SscPolynomialProgram

open Ssc Ssc.D1 Ssc.D1.WordRing

theorem solution {v w : ℕ} {A R : Type} [CommRing R]
    (K : Kernel v) (params : WordCode.Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc)
    (interpret : A→R) (arithmetic : ops.Correct interpret) (x : A) (cs : List A) (s : WordCode.Store (v+32))
    (env : Agrees K.settings (s ∘ CoefficientProgram.internal v) params)
    (zero : s (WordPlan.publicPort v 0)=enc ops.zero) (arg : s (WordPlan.publicPort v 1)=enc x)
    (source : s (WordPlan.publicPort v 3)=cs.flatMap enc) (width : (s (WordPlan.publicPort v 4)).length=w)
    (count : (s (WordPlan.publicPort v 5)).length=cs.length) :
    ∃ y, (PolynomialProgram.evaluate K).proc.result s (WordPlan.publicPort v 2)=enc y ∧
      interpret y=(RingCode.readPolynomial interpret cs).eval (interpret x) := by
  refine ⟨PolynomialProgram.read ops x cs,PolynomialProgram.correct K params ops enc fixed valid _ _ _ env zero arg source width count,?_⟩
  generalize cs=as
  induction as with
  | nil => simp [PolynomialProgram.read,RingCode.readPolynomial,arithmetic.1]
  | cons a as ih =>
    change interpret (ops.add a (ops.mul x (PolynomialProgram.read ops x as)))=_
    simp [RingCode.readPolynomial,arithmetic.2.1,arithmetic.2.2.2,ih]
