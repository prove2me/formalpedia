-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WaveWords.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:21:42.137929+00:00
-- url     : https://prove2.me/submissions/7fb43bbf-36e3-42a7-834b-ceee910a0718

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveWords
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Mult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem good_add_aux {T T' : (Mat n → V) → (Mat n → V)} (hT : Good T) (hT' : Good T') :
    Good (fun f => T f + T' f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    exact (hT.1 f hf).add (hT'.1 f hf)
  · intro f h a b hf hh x hx
    simp only [Pi.add_apply]
    rw [hT.2.1 f h a b hf hh x hx, hT'.2.1 f h a b hf hh x hx, smul_add, smul_add]
    abel
  · intro f f' hff' x hx
    simp only [Pi.add_apply]
    rw [hT.2.2 f f' hff' hx, hT'.2.2 f f' hff' hx]

theorem good_zero_aux : Good (n := n) (V := V) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f _; exact contDiffOn_const
  · intro f h a b _ _ x _; simp
  · intro f f' _ x _; rfl

theorem solution {ι : Type} (s : Finset ι) (T : ι → (Mat n → V) → (Mat n → V))
    (h : ∀ i, Good (T i)) : Good (fun f => ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero_aux
  | insert j s hj ih =>
    have e : (fun f => ∑ i ∈ insert j s, T i f) = fun f => T j f + ∑ i ∈ s, T i f := by
      funext f; rw [Finset.sum_insert hj]
    rw [e]
    exact good_add_aux (h j) ih

