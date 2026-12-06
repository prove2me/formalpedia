-- Prove2me | solution 1 for ShorAdditivityEquiv.msw_converse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:56:52.785195+00:00
-- url     : https://prove2.me/submissions/c7b89083-b7e5-4ed7-8abf-80e00137677b

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms
open scoped ComplexOrder Matrix
namespace ShorAdditivityEquiv

/-- Shor, *Equivalence of Additivity Questions in Quantum Information Theory*, arXiv:quant-ph/0305035v4, §3, p.6, unnumbered: "Conversely, if we are given a bipartite state σ ∈ HA ⊗ HB, we can
find an input space Hin with dim Hin = rank σ, a density matrix ρ ∈ Hin, and a unitary embedding
U : Hin → Hout such that U(ρ) = σ. [...] Note that since we chose dim Hin = rank σ = rank ρ, ρ
has full rank in Hin."

**Formalization Note.** `H_in` is `ℂ^{rank σ}`, indexed by `Fin σ.rank`. The unitary embedding
`U(ρ) = VρV†` into `H_A ⊗ H_B` (the space `H_out` of the sentence, as the previous paragraph
says) is a matrix `V : (A × B) × Fin (rank σ)` with `V†V = 1`. "ρ is a density matrix of full
rank" is `ρ.PosDef ∧ ρ.trace = 1`. The channel `N(µ) = Tr_B U(µ)` of the next sentence is then a
definition, not a claim, and is not restated. -/

theorem _root_.solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (σ : Matrix (A × B) (A × B) ℂ) (hσ : IsDensityMatrix σ) :
    ∃ (V : Matrix (A × B) (Fin σ.rank) ℂ) (ρ : Matrix (Fin σ.rank) (Fin σ.rank) ℂ),
      Vᴴ * V = 1 ∧ ρ.PosDef ∧ ρ.trace = 1 ∧ V * ρ * Vᴴ = σ := by
  classical
  let H := hσ.1.isHermitian
  let I := {i // H.eigenvalues i ≠ 0}
  let e : Fin σ.rank ≃ I := (finCongr H.rank_eq_card_non_zero_eigs).trans (Fintype.equivFin I).symm
  let f (i : Fin σ.rank) : A × B := (e i).val
  let U : Matrix (A × B) (A × B) ℂ := H.eigenvectorUnitary
  let V : Matrix (A × B) (Fin σ.rank) ℂ := fun i j => U i (f j)
  let ρ : Matrix (Fin σ.rank) (Fin σ.rank) ℂ := Matrix.diagonal fun i => (H.eigenvalues (f i) : ℂ)
  have iso : Vᴴ * V = 1 := by
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
    ext i j
    change (Uᴴ * U) (f i) (f j) = _
    rw [hu]; simp [Matrix.one_apply, f, Subtype.val_inj, e.injective.eq_iff]
  have factor : V * ρ * Vᴴ = σ := by
    conv_rhs => rw [H.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext i j
    change (V * ρ * Vᴴ) i j = ((U * Matrix.diagonal (fun k => (H.eigenvalues k : ℂ))) * Uᴴ) i j
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [ρ,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    let a (k : A × B) := U i k * (H.eigenvalues k : ℂ) * star (U j k)
    change (∑ k, a ((e k).val)) = ∑ k, a k
    rw [e.sum_comp (fun k : I => a k.val)]
    have h := Fintype.sum_subtype_add_sum_subtype (fun k => H.eigenvalues k ≠ 0) a
    have zero (k : {k // ¬ H.eigenvalues k ≠ 0}) : a k.val = 0 := by simp [a,not_ne_iff.mp k.property]
    simpa only [zero,Finset.sum_const_zero,add_zero] using h
  refine ⟨V,ρ,iso,Matrix.PosDef.diagonal ?_,?_,factor⟩
  · intro i
    exact_mod_cast lt_of_le_of_ne (hσ.1.eigenvalues_nonneg (f i)) (Ne.symm (e i).property)
  · have t := congrArg Matrix.trace factor
    rwa [Matrix.trace_mul_cycle,iso,one_mul,hσ.2] at t

end ShorAdditivityEquiv
