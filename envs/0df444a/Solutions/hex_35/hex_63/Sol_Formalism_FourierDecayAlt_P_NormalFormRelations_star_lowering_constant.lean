-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.star_lowering_constant
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:59:14.990253+00:00
-- url     : https://prove2.me/submissions/34383194-c39d-401d-bf5b-fe65df1082d6

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd
open Formalism.FourierDecayAlt.Fr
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
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
theorem _root_.solution (hS : IsStarLevel L) {Y : ℂ} (hY : star Y = Y) : star (L.l0 (Y - 1)) = L.m0 Y  := by
  have cm : ∀ x ∈ L.fns, ∀ y ∈ L.fns, Commute x y := fun x hx y hy => L.fns_comm x hx y hy
  have sz : star L.ζ = L.ζb := hS.1
  have szb : star L.ζb = L.ζ := by rw [← sz, star_star]
  have sg : star L.GG = L.GG := by
    have c : L.ζ * L.ζb = L.ζb * L.ζ := cm L.ζ (show L.ζ ∈ L.fns by simp [Formalism.FourierDecayAlt.R.LevelData.fns]) L.ζb (show L.ζb ∈ L.fns by simp [Formalism.FourierDecayAlt.R.LevelData.fns])
    rw [L.GG_def, star_sub, star_mul, szb, sz, ← algebraMap_star_comm, hS.2.2]
  have sgi : star L.GGi = L.GGi := by
    have h1 : L.GG * star L.GGi = 1 := by
      have := congrArg star L.GGi_GG
      rwa [star_mul, sg, star_one] at this
    calc star L.GGi = (L.GGi * L.GG) * star L.GGi := by rw [L.GGi_GG, one_mul]
      _ = L.GGi := by rw [mul_assoc, h1, mul_one]
  have sn : star L.nab = L.nabs := hS.2.1
  unfold Formalism.FourierDecayAlt.R.LevelData.l0 Formalism.FourierDecayAlt.R.LevelData.m0
  rw [star_sub, star_neg, sn, star_mul, star_mul, sgi, szb, ← algebraMap_star_comm]
  have e1 : star (Y - 1 + 1 / 2) = Y - 1 / 2 := by
    rw [star_add, star_sub, hY, star_one, star_div₀, star_one, star_ofNat]; ring
  have e2 : L.GGi * L.ζ = L.ζ * L.GGi := cm L.GGi (show L.GGi ∈ L.fns by simp [Formalism.FourierDecayAlt.R.LevelData.fns]) L.ζ (show L.ζ ∈ L.fns by simp [Formalism.FourierDecayAlt.R.LevelData.fns])
  rw [e1, e2, Algebra.commutes]

