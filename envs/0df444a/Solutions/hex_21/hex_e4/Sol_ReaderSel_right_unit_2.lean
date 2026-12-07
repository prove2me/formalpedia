-- Prove2me | solution 2 for ReaderSel.right_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:34.774673+00:00
-- url     : https://prove2.me/submissions/224aa10b-6e28-4b57-9202-623419b63886

module
public import Definitions.hex_62.hex_c0.Def_LeanPool_FormalLearningTheory_PureMath_ReaderMonad
set_option autoImplicit true
@[expose] public section
public section
universe u v w
theorem solution {ι : Type u} {α : Type v} {γ : Type w}
    (r : ReaderSel ι α γ) (i₀ : ι) (a : α) :
    (r.bind (fun v => ReaderSel.pure i₀ (fun _ => v))).eval a = r.eval a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
