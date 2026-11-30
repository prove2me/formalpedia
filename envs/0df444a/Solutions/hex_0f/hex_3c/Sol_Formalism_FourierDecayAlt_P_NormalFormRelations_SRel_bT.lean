-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.bT
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:59:09.456038+00:00
-- url     : https://prove2.me/submissions/a9cd05dc-e4c8-4754-a8f1-3aaad385f8f3

import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
variable (R)
variable {R}
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution {σ : Wd.Site A} {σ' : Wd.Site A'} (h : R.Site σ σ') (w : List (Letter ℂ S)) :
    (R.mat (Ix S)).r (Wd.bT σ w) (Wd.bT σ' w)  := by
  have al : ∀ c : ℂ, R.r (algebraMap ℂ A c) (algebraMap ℂ A' c) := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact R.smul c R.one
  have ng : ∀ {a : A} {a' : A'}, R.r a a' → R.r (-a) (-a') := fun {a a'} h => by
    have := R.smul (-1) h
    rwa [neg_one_smul, neg_one_smul] at this
  have vl : ∀ l : Wd.Letter ℂ S, (R.mat (Wd.Ix S)).r (Wd.vlet σ l) (Wd.vlet σ' l) := by
    intro l
    have ts : ∀ (Y : ℂ) (i j : Fin 2), R.r (Wd.Ts σ Y i j) (Wd.Ts σ' Y i j) := by
      intro Y i j
      unfold Wd.Ts
      fin_cases i <;> fin_cases j
      · exact R.add (al Y) h.1
      · exact ng h.2.1
      · exact h.2.2
      · exact R.zero
    unfold Wd.vlet Wd.ins
    refine Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.sum (R := R.mat (Wd.Ix S)) _ (fun i _ => ?_)
    refine Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.sum (R := R.mat (Wd.Ix S)) _ (fun j _ => ?_)
    refine (R.mat (Wd.Ix S)).mul (fun x y => ?_) ?_
    · unfold Wd.eU
      rw [Matrix.of_apply, Matrix.of_apply]
      split_ifs
      · exact R.one
      · exact R.zero
    · unfold Wd.lift0
      rw [Matrix.map_apply, Matrix.map_apply]
      refine Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.io ?_
      split_ifs
      · exact ts _ _ _
      · rw [Matrix.map_apply, Matrix.map_apply]; exact R.star (ts _ _ _)
  induction w with
  | nil => exact (R.mat (Wd.Ix S)).one
  | cons l w ih => exact (R.mat (Wd.Ix S)).mul (vl l) ih

