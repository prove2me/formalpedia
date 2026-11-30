-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.exists_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:54:48.563463+00:00
-- url     : https://prove2.me/submissions/768e157b-2e87-4e33-94ef-b9933e098208

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution {k : Type} [Field k] (v : Fin n → Ix n → k) (hv : LinearIndependent k v) :
    ∃ G : GL (Ix n) k, ∀ j c, G.1 (Sum.inr j) c = v j c := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span k (Set.range v))
  have hcard : Fintype.card (GlobalTheory.CompanionTheory.Jp.Ix n) = n + n :=
    (Fintype.card_congr (Equiv.refl _ : GlobalTheory.CompanionTheory.Jp.Ix n ≃ (Fin n ⊕ Fin n))).trans (by simp)
  have hfin : Module.finrank k W = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
      hcard] at h1
    omega
  let b := Module.finBasisOfFinrankEq k W hfin
  let u : Fin n → GlobalTheory.CompanionTheory.Jp.Ix n → k := fun j => (b j : GlobalTheory.CompanionTheory.Jp.Ix n → k)
  have hu : LinearIndependent k u := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hle : Submodule.span k (Set.range u) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  have hsum : LinearIndependent k (Sum.elim u v) :=
    LinearIndependent.sum_type hu hv (Disjoint.mono_left hle hW.disjoint.symm)
  have hM : IsUnit (Matrix.of (Sum.elim u v) : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) k) :=
    (Matrix.linearIndependent_rows_iff_isUnit
      (A := (Matrix.of (Sum.elim u v) : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) k))).mp hsum
  refine ⟨hM.unit, fun j c => ?_⟩
  first
  | rfl
  | (rw [IsUnit.unit_spec]; rfl)
  | simp
end GlobalTheory.CompanionTheory.Jp.Hgt
