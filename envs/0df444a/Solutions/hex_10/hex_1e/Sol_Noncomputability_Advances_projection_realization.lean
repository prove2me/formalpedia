-- Prove2me | solution 1 for Noncomputability.Advances.projection_realization
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:17:47.226828+00:00
-- url     : https://prove2.me/submissions/51cba18c-feac-4c2c-80bd-ca025f147a5e

import Definitions.hex_4b.hex_4d.Def_NCLimits
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_66.hex_80.Def_NCInterfaces

/- Manuscript.Realization -/
section
/-! # From a bipartite projection to a channel

The input basis consists of the eigenvectors with eigenvalue one.
The construction fixes the channel before the rate is chosen.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity.Channels
open scoped Matrix

theorem projection_expectation {d e : ℕ} (P : Bipartite d e)
    (hP : P.IsHermitian) (hi : P * P = P) (n : ℕ)
    (y : PairWords (Fin d) (Fin e) (n+1) → ℂ) :
    let A := wordMatrix (n := n+1) (fun _ => P)
    star y ⬝ᵥ (A *ᵥ y) = ((∑ i, Complex.normSq ((A *ᵥ y) i) : ℝ) : ℂ) := by
  intro A
  have hA : A.IsHermitian := wordMatrix_isHermitian _ (fun _ => hP)
  have hAA : A * A = A := by simp only [A, wordMatrix_mul, hi]
  change _ = (Dilation.energy (A *ᵥ y) : ℂ)
  rw [← Dilation.self_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hA.eq, hAA]

/-- Keep the nonzero eigenspaces of a projection. Each retained eigenvalue is one. -/
private lemma columns {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ)
    (hP : P.IsHermitian) (hi : P * P = P) :
    ∃ V : Matrix I (Fin P.rank) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let U := hP.eigenvectorUnitary
  let z (i : I) : ℂ := hP.eigenvalues i
  let D := Matrix.diagonal z
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hs : P = f D := hP.spectral_theorem
  have hh : D * D = D := by
    have h : f (D * D) = f D := by rw [map_mul, ← hs, hi]
    exact f.injective h
  have hz (i : I) (hi' : hP.eigenvalues i ≠ 0) : z i = 1 := by
    have hzi : z i ≠ 0 := Complex.ofReal_ne_zero.mpr hi'
    have he : z i * z i = z i := by
      simpa only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] using
        congrArg (fun M => M i i) hh
    exact mul_left_cancel₀ hzi (he.trans (mul_one _).symm)
  let e := (Fintype.equivFinOfCardEq hP.rank_eq_card_non_zero_eigs.symm).symm
  let j (k : Fin P.rank) := (e k).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  let V := Matrix.of fun i k => (U : Matrix I I ℂ) i (j k)
  refine ⟨V, ?_, ?_⟩
  · ext a b
    have hu := congrArg (fun M : Matrix I I ℂ => M (j a) (j b)) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hj.eq_iff, V,
      Matrix.of_apply, Matrix.conjTranspose_apply] using hu
  · calc
      _ = f D := by
        ext a b
        unfold f
        rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [D, Matrix.star_apply, Matrix.conjTranspose_apply, Matrix.mul_diagonal,
          V, Matrix.of_apply]
        refine Fintype.sum_of_injective j hj _ _ ?_ ?_
        · intro i outside
          have hzero : hP.eigenvalues i = 0 := by
            by_contra h
            obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
            exact outside ⟨k,congrArg Subtype.val hk⟩
          simp [z, hzero]
        · intro k
          rw [hz (j k) (e k).property, mul_one]
      _ = P := hs.symm

/-- Unstack the isometry in the order output, environment. -/
private def fromColumns {a d e : ℕ} (V : Matrix (Fin d × Fin e) (Fin a) ℂ)
    (hV : Vᴴ * V = 1) : KrausChannel (Fin a) (Fin d) (Fin e) where
  kraus := fun b => Matrix.of fun i j => V (i,b) j
  complete := by
    rw [← hV]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm

theorem projection_realization {d e : ℕ} (P : Bipartite d e)
    (hP : P.IsHermitian) (hi : P * P = P) (hne : P ≠ 0) :
    ∃ (ha : 0 < P.rank) (hd : 0 < d)
      (N : KrausChannel (Fin P.rank) (Fin d) (Fin e)),
      let T : Channel := ⟨P.rank, d, e, ha, hd, N⟩
      let V : Matrix (Fin d × Fin e) (Fin P.rank) ℂ := Matrix.of fun p i => N.kraus p.2 p.1 i
      Vᴴ * V = 1 ∧ V * Vᴴ = P ∧
        ∀ R : ℝ, 0 ≤ R →
          IsLeast {b : ℝ | UniformBound P R b} (Lambda T R) ∧
          projectionBase P R = Lambda T R ∧
          (R < T.hInf ↔ ∃ b : ℚ, 0 < b ∧ b < 1 ∧ UniformBound P R b) ∧
          (T.hInf ≤ R ↔ projectionBase P R = 1) := by
  obtain ⟨V,hV,hVP⟩ := columns P hP hi
  have ha : 0 < P.rank := by
    rw [hP.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
    have h : hP.eigenvalues ≠ 0 := mt hP.eigenvalues_eq_zero_iff.mp hne
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp h
    exact ⟨i,hi'⟩
  have hd : 0 < d := by
    have h := ha.trans_le P.rank_le_card_height
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact Nat.pos_of_mul_pos_right h
  let T : Channel := ⟨P.rank, d, e, ha, hd, fromColumns V hV⟩
  refine ⟨ha,hd,T.kraus,hV,hVP,?_⟩
  intro R hR
  have hu (b : ℝ) : UniformBound P R b ↔ Lambda T R ≤ b := by
    have he : rangeProj T = P := hVP
    exact (congrArg (fun Q : Bipartite d e => UniformBound Q R b) he.symm).to_iff.trans
      (uniform_iff T R b)
  have hl : IsLeast {b : ℝ | UniformBound P R b} (Lambda T R) :=
    ⟨(hu _).mpr le_rfl,fun b hb => (hu b).mp hb⟩
  have he : projectionBase P R = Lambda T R := hl.csInf_eq
  refine ⟨hl,he,?_,?_⟩
  · rw [(decay_criterion T R hR).1]
    constructor
    · intro h
      obtain ⟨b,l,u⟩ := exists_rat_btwn h
      exact ⟨b, Rat.cast_pos.mp ((base_pos T R).trans l),
        by exact_mod_cast u, (hu _).mpr l.le⟩
    · rintro ⟨b,_,hb,hb'⟩
      exact ((hu _).mp hb').trans_lt (by exact_mod_cast hb)
  · rw [he, ← not_lt, (decay_criterion T R hR).1, not_lt]
    exact ⟨fun h => le_antisymm (base_le_one T R) h, fun h => h.ge⟩

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open Nonadditivity.Channels
open scoped Matrix

theorem solution : ∀ {d e : ℕ} (P : Bipartite d e)
    (hP : P.IsHermitian) (hi : P * P = P) (hne : P ≠ 0),
    ∃ (ha : 0 < P.rank) (hd : 0 < d)
      (N : KrausChannel (Fin P.rank) (Fin d) (Fin e)),
      let T : Channel := ⟨P.rank, d, e, ha, hd, N⟩
      let V : Matrix (Fin d × Fin e) (Fin P.rank) ℂ := Matrix.of fun p i => N.kraus p.2 p.1 i
      Vᴴ * V = 1 ∧ V * Vᴴ = P ∧
        ∀ R : ℝ, 0 ≤ R →
          IsLeast {b : ℝ | UniformBound P R b} (Lambda T R) ∧
          projectionBase P R = Lambda T R ∧
          (R < T.hInf ↔ ∃ b : ℚ, 0 < b ∧ b < 1 ∧ UniformBound P R b) ∧
          (T.hInf ≤ R ↔ projectionBase P R = 1) :=
  @Noncomputability.Advances.projection_realization
