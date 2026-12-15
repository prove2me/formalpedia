-- Prove2me | solution 1 for AmortChanDiv.proposition_33
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:14:09.090933+00:00
-- url     : https://prove2.me/submissions/ed9482f8-9f0d-4681-99cf-39ad2e98a9d9

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

open AmortChanDiv RegChannelRenyi

namespace AmortChanDiv33

variable {a b e r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e] [Fintype r] [DecidableEq r]

/-- Reindexing `(R × A) × E → R × (A × E)`. -/
def assocMap : MatrixMap ((r × a) × e) (r × (a × e)) ℂ :=
  MatrixMap.submatrix ℂ (Equiv.prodAssoc r a e).symm

lemma assocMap_cptp : IsCPTP (assocMap (r := r) (a := a) (e := e)) := by
  refine ⟨MatrixMap.IsCompletelyPositive.submatrix _, ?_⟩
  intro x
  simp only [assocMap, MatrixMap.submatrix, Matrix.trace]
  exact Fintype.sum_equiv (Equiv.prodAssoc r a e).symm _ _ (fun _ => rfl)

lemma idTensor_appendState (θ : Matrix e e ℂ) (ρ : Matrix (r × a) (r × a) ℂ) :
    (MatrixMap.id r ℂ ⊗ₖₘ appendState (a := a) θ) ρ = assocMap (ρ ⊗ₖ θ) := by
  ext ⟨r1, a1, e1⟩ ⟨r2, a2, e2⟩
  rw [MatrixMap.kron_def]
  simp [MatrixMap.id, appendState, assocMap, MatrixMap.submatrix, Matrix.single_apply,
    Matrix.kroneckerMap_apply]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  show _ = ρ (r1, a1) (r2, a2) * θ e1 e2
  ring

lemma idTensor_envParam (P : MatrixMap (a × e) b ℂ) (θ : Matrix e e ℂ)
    (ρ : Matrix (r × a) (r × a) ℂ) :
    idTensor r (envParam P θ) ρ = (idTensor r P ∘ₗ assocMap) (ρ ⊗ₖ θ) := by
  have : idTensor r (envParam P θ) = idTensor r P ∘ₗ (MatrixMap.id r ℂ ⊗ₖₘ appendState θ) := by
    unfold idTensor envParam
    rw [← MatrixMap.kron_comp_distrib]
    rfl
  rw [this, LinearMap.comp_apply, idTensor_appendState]
  rfl

lemma density_kron {ρ : Matrix a a ℂ} {θ : Matrix e e ℂ} (hρ : IsDensity ρ) (hθ : IsDensity θ) :
    IsDensity (ρ ⊗ₖ θ) :=
  ⟨hρ.1.kronecker hθ.1, by rw [Matrix.trace_kronecker, hρ.2, hθ.2, one_mul]⟩

lemma idTensor_cptp {P : MatrixMap (a × e) b ℂ} (hP : IsCPTP P) :
    IsCPTP (idTensor r P) :=
  ⟨MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hP.1,
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hP.2⟩

end AmortChanDiv33

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

open AmortChanDiv33 in
theorem solution [Nonempty a] {e : Type} [Fintype e] [DecidableEq e]
    (P : MatrixMap (a × e) b ℂ) (hP : IsCPTP P) (θN θM : Matrix e e ℂ) (hθN : IsDensity θN)
    (hθM : IsDensity θM)
    (D : DivFamily) (hD : IsGenDiv D) (hSub : IsSubadditive D) :
    amortD D (envParam P θN) (envParam P θM) ≤ D e θN θM := by
  refine iSup_le fun k => iSup_le fun ρ => iSup_le fun σ => iSup_le fun hρσ => ?_
  obtain ⟨hρ, hσ⟩ := hρσ
  have hΦ : IsCPTP (idTensor (Fin (k + 1)) P ∘ₗ assocMap) :=
    ⟨MatrixMap.IsCompletelyPositive.comp assocMap_cptp.1 (idTensor_cptp hP).1,
      MatrixMap.IsTracePreserving.comp assocMap_cptp.2 (idTensor_cptp hP).2⟩
  rw [idTensor_envParam, idTensor_envParam]
  have h1 := hD.1 _ _ _ hΦ _ _ (density_kron hρ hθN) (density_kron hσ hθM)
  have h2 := hSub _ _ ρ σ θN θM hρ hσ hθN hθM
  exact EReal.sub_le_of_le_add' (h1.trans h2)
