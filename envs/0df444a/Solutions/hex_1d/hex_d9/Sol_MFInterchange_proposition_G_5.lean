-- Prove2me | solution 1 for MFInterchange.proposition_G_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:11:34.140583+00:00
-- url     : https://prove2.me/submissions/335dd4f9-83ea-4278-bbf6-abb50a8495a0

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_97.hex_67.Thm_MFInterchange_lemma_G_3
import Theorems.hex_84.hex_ac.Thm_MFInterchange_lemma_G_4
import Theorems.hex_7d.hex_8c.Thm_MFInterchange_proposition_2_2

/-!
# Proposition G.5 (MFInterchange): comparison of the `S_n` mixer with the local Davies generator

Strategy.
* `Re ⟨O, -L_{S_n} O⟩_ρ = (1/n) ∑_{u<v} ‖[T_uv, O]‖²_ρ` (each swap is a Hermitian involution
  commuting with `H`).
* Each `T_uv` commutes with `H`, so `‖[T_uv, O]‖² = ∑_ν ‖[T_uv, O_ν]‖²` (Bohr components of `O`).
* Fierz identity / completeness of `{1, λ_α}`: `T_uv = (1/d) 1 + (1/2) ∑_α λ_α^{(u)} λ_α^{(v)}`, so
  `[T_uv, Y] = ∑_α d [J_u^α J_v^α, Y]`; Cauchy–Schwarz and Lemma G.3 (with `Γ` from Lemma G.4)
  bound `‖[T_uv, Y]‖²` by `2Γ² d²(d²-1) ∑_α (‖[J_u^α, Y]‖² + ‖[J_v^α, Y]‖²)`.
* Frequency exchange `∑_ν ‖[J, O_ν]‖² = ∑_ω ‖[J(ω), O]‖²`, the Bohr bandwidth `|ω| ≤ d+1`
  (Lemma G.4) and the Davies Dirichlet-form identity
  `Re ⟨O, -L O⟩ = ½ ∑_ω ∑_a e^{-β|ω|/2} ‖[J_a(ω), O]‖²` give
  `∑_{i,α,ν} ‖[J_i^α, O_ν]‖² ≤ 2 e^{β(d+1)/2} Re ⟨O, -L_loc O⟩`.
The generic Davies/KMS machinery is adapted from the accepted proof of
`DaviesMFHeis.proposition_E_3` (Apache-2.0 Formal Papers / Tau Ceti / PaperLib material).
-/

open Matrix Filter Topology

noncomputable section

namespace G5Aux


/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/

/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, Matrix.IsHermitian.mul_cfc hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, Matrix.IsHermitian.cfc_mul hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix

end

section

/- Released under the Apache 2.0 license. -/

section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projectors at distinct real energies have orthogonal ranges. -/
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]


end PaperLib.Matrix

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))


end Papers.arxiv_2607_21798

end

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl


end Papers.arxiv_2607_21798

end

end


/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, Matrix.IsHermitian.trace_cfc hH]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']

end Papers.arxiv_2607_21798

end


/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

omit [DecidableEq d] in
private theorem kms_commutator_symm_aux (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (R X Y : Matrix d d ℂ) (hc : Commute R H) :
    (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub]
  have e1 : (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * R * (H * Y)).trace := by
    calc (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * (H * R) * Y).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R * Xᴴ * (R * H) * Y).trace := by rw [hc.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e2 : (R * (H * Xᴴ) * R * Y).trace = (R * Xᴴ * R * (Y * H)).trace := by
    calc (R * (H * Xᴴ) * R * Y).trace = ((R * H) * (Xᴴ * R * Y)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((H * R) * (Xᴴ * R * Y)).trace := by rw [hc.eq]
      _ = (H * (R * Xᴴ * R * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = (R * Xᴴ * R * Y * H).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, e2]

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  have hc : Commute (thermalWeight H (β / 2)) H := by
    unfold thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  rw [kms_commutator_symm_aux H hH _ X Y hc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def forwardTerm (B Y : Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem trace_forward_add_reverse (R B X Y : Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, Matrix.IsHermitian.trace_cfc hH]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798

end

section

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798

end

section

/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm

theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]

end HeisenbergPort

end
namespace Papers.arxiv_2607_21798
open Matrix
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩

/-- A jump commuting with the Hamiltonian has only its zero-frequency component. -/
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.spectral_projectors_orthogonal H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw


end Papers.arxiv_2607_21798
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Frequency addition in the commutator comparison

For a jump and an observable, splitting either one into Bohr components gives the
same total squared commutator norm. Splitting both resolves the common sum into
orthogonal pieces, grouping first by the jump frequency and then by the observable frequency.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix

variable {d : Type*} [Fintype d]

private abbrev bracket (A B : Matrix d d ℂ) := A * B - B * A

private theorem bracket_frequency (H A B : Matrix d d ℂ) (ω ν : ℝ)
    (hA : bracket H A = ω • A) (hB : bracket H B = ν • B) :
    bracket H (bracket A B) = (ω + ν) • bracket A B := by
  classical
  calc
    _ = bracket (bracket H A) B + bracket A (bracket H B) := by unfold bracket; noncomm_ring
    _ = _ := by
      rw [hA, hB]
      simp only [bracket, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, add_smul]

variable [DecidableEq d]

private theorem kms_pythagoras {ι : Type*} (s : Finset ι)
    (H : Matrix d d ℂ) (β : ℝ) (f : ι → Matrix d d ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gibbsKMS H β (f i) (f j) = 0) :
    gibbsKMS H β (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, gibbsKMS H β (f i) (f i) := by
  classical
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_eq_single i
  · intro j hj hji
    exact hf j hj i hi hji
  · exact fun h ↦ (h hi).elim

/-- The frequency interchange in Proposition E.3, for general jumps and observables. -/
theorem gibbsKMS_commutator_frequency_exchange (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (β : ℝ) (J X : Matrix d d ℂ) :
    let D := fun A B : Matrix d d ℂ ↦ A * B - B * A
    let C := bohrComponent H hH
    (∑ ν ∈ bohrFrequencies H hH, gibbsKMS H β (D J (C ν X)) (D J (C ν X))) =
      ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (D (C ω J) X) (D (C ω J) X) := by
  classical
  intro D C
  let F := bohrFrequencies H hH
  let B := fun ω ν ↦ D (C ω J) (C ν X)
  have hB (ω ν : ℝ) : bracket H (B ω ν) = (ω + ν) • B ω ν :=
    bracket_frequency _ _ _ _ _ (hamiltonian_commutator_bohrComponent ..)
      (hamiltonian_commutator_bohrComponent ..)
  have h₁ (ν) : D J (C ν X) = ∑ ω ∈ F, B ω ν := by
    conv_lhs => rw [← sum_bohrComponent H hH J]
    simp only [D, B, C, F, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have h₂ (ω) : D (C ω J) X = ∑ ν ∈ F, B ω ν := by
    conv_lhs => rw [← sum_bohrComponent H hH X]
    simp only [D, B, C, F, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [h₁, h₂]
  have hrow (ω) := kms_pythagoras F H β (B ω) fun i _ j _ hij ↦
    gibbsKMS_orthogonal_of_commutator H hH β (add_right_injective ω |>.ne hij) _ _
      (hB ω i) (hB ω j)
  have hcol (ν) := kms_pythagoras F H β (fun ω ↦ B ω ν) fun i _ j _ hij ↦
    gibbsKMS_orthogonal_of_commutator H hH β (add_left_injective ν |>.ne hij) _ _
      (hB i ν) (hB j ν)
  simp only [hrow, hcol]
  exact Finset.sum_comm

end Papers.arxiv_2607_21798

end
end
end
end
end G5Aux

namespace G5Aux
open MFInterchange

variable {d : ℕ}

/-- The extended Gell-Mann family `{1, λ_α}`. -/
def gmExt (G : GellMann d) : Option (Fin (d ^ 2 - 1)) → Matrix (Fin d) (Fin d) ℂ
  | none => 1
  | some α => G.gm α

/-- normalizations -/
def gmNorm (d : ℕ) : Option (Fin (d ^ 2 - 1)) → ℂ
  | none => d
  | some _ => 2

theorem gmExt_orth (G : GellMann d) (i j : Option (Fin (d ^ 2 - 1))) :
    trace (gmExt G j * gmExt G i) = if i = j then gmNorm d i else 0 := by
  rcases i with _ | a <;> rcases j with _ | b
  · simp [gmExt, gmNorm]
  · simp [gmExt, G.traceless]
  · simp [gmExt, G.traceless]
  · simp only [gmExt, gmNorm, G.orth, Option.some.injEq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem gmNorm_ne (hd : 1 ≤ d) (i : Option (Fin (d ^ 2 - 1))) : gmNorm d i ≠ 0 := by
  rcases i with _ | a
  · simp [gmNorm]; omega
  · simp [gmNorm]

theorem gmExt_trace_sum (G : GellMann d) (g : Option (Fin (d ^ 2 - 1)) → ℂ)
    (j : Option (Fin (d ^ 2 - 1))) :
    trace (gmExt G j * ∑ i, g i • gmExt G i) = g j * gmNorm d j := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, gmExt_orth, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem gmExt_linInd (G : GellMann d) (hd : 1 ≤ d) : LinearIndependent ℂ (gmExt G) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := gmExt_trace_sum G g j
  rw [hg, Matrix.mul_zero, Matrix.trace_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (gmNorm_ne hd j)

theorem gmExt_span (G : GellMann d) (hd : 1 ≤ d) :
    Submodule.span ℂ (Set.range (gmExt G)) = ⊤ := by
  apply (gmExt_linInd G hd).span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_matrix, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self]
  have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [sq]; rw [sq] at this; omega

theorem gm_expand (G : GellMann d) (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    M = ∑ i, (trace (gmExt G i * M) / gmNorm d i) • gmExt G i := by
  have hM : M ∈ Submodule.span ℂ (Set.range (gmExt G)) := by
    rw [gmExt_span G hd]; trivial
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hM
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gmExt_trace_sum, mul_div_cancel_right₀ _ (gmNorm_ne hd i)]

/-- Fierz identity. -/
theorem fierz (G : GellMann d) (hd : 1 ≤ d) (p q r s : Fin d) :
    ∑ α, G.gm α q p * G.gm α r s =
      2 * ((if p = r then 1 else 0) * (if q = s then 1 else 0)) -
        (2 / d) * ((if p = q then 1 else 0) * (if r = s then 1 else 0)) := by
  have h := congrFun (congrFun (gm_expand G hd (Matrix.single p q (1 : ℂ))) r) s
  rw [Fintype.sum_option] at h
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, gmExt, gmNorm,
    one_mul, smul_eq_mul] at h
  have ht : ∀ α, trace (G.gm α * Matrix.single p q (1 : ℂ)) = G.gm α q p := by
    intro α
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and,
      mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]
  have htr : trace (Matrix.single p q (1 : ℂ)) = if p = q then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, ite_and]
    simp [Finset.sum_ite_eq, eq_comm]
  have hs : Matrix.single p q (1 : ℂ) r s = if p = r then (if q = s then 1 else 0) else 0 := by
    simp only [Matrix.single_apply, ite_and]
  have ho : (1 : Matrix (Fin d) (Fin d) ℂ) r s = if r = s then 1 else 0 := Matrix.one_apply
  simp only [ht, htr, hs, ho] at h
  generalize hS : ∑ α, G.gm α q p / 2 * G.gm α r s = S at h
  have e : ∑ α, G.gm α q p * G.gm α r s = 2 * S := by
    rw [← hS, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_; ring
  rw [e]
  split_ifs at h ⊢ <;> linear_combination (-2 : ℂ) * h

variable {n : ℕ}

theorem siteOp_mul_apply (u v : Fin n) (huv : u ≠ v) (A B : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin n → Fin d) :
    (siteOp u A * siteOp v B) x y =
      if (∀ k, k ≠ u → k ≠ v → x k = y k) then A (x u) (y u) * B (x v) (y v) else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x u (y u))]
  · simp only [siteOp, Matrix.of_apply, Function.update_self, Function.update_of_ne huv.symm]
    have h1 : ∀ j, j ≠ u → x j = Function.update x u (y u) j := fun j hj => by
      rw [Function.update_of_ne hj]
    rw [if_pos h1]
    by_cases hC : ∀ k, k ≠ u → k ≠ v → x k = y k
    · have h2 : ∀ j, j ≠ v → Function.update x u (y u) j = y j := by
        intro j hj
        by_cases hju : j = u
        · subst hju; simp
        · rw [Function.update_of_ne hju]; exact hC j hju hj
      rw [if_pos h2, if_pos hC]
    · have h2 : ¬ ∀ j, j ≠ v → Function.update x u (y u) j = y j := by
        intro h; apply hC; intro k hku hkv
        have := h k hkv
        rwa [Function.update_of_ne hku] at this
      rw [if_neg h2, if_neg hC, mul_zero]
  · intro z _ hz
    simp only [siteOp, Matrix.of_apply]
    by_cases h1 : ∀ j, j ≠ u → x j = z j
    · by_cases h2 : ∀ j, j ≠ v → z j = y j
      · exfalso; apply hz
        funext j
        by_cases hju : j = u
        · subst hju; simp [h2 j huv]
        · rw [Function.update_of_ne hju]; exact (h1 j hju).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapOp_apply' (u v : Fin n) (huv : u ≠ v) (x y : Fin n → Fin d) :
    swapOp d u v x y = if (∀ k, k ≠ u → k ≠ v → x k = y k) then
      (if x u = y v then (if x v = y u then 1 else 0) else 0) else 0 := by
  simp only [swapOp, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, Equiv.symm_swap]
  have key : x = y ∘ Equiv.swap u v ↔
      ((∀ k, k ≠ u → k ≠ v → x k = y k) ∧ x u = y v ∧ x v = y u) := by
    constructor
    · rintro rfl
      refine ⟨fun k hku hkv => ?_, ?_, ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hku hkv]
      · simp
      · simp
    · rintro ⟨h1, h2, h3⟩
      funext k
      by_cases hku : k = u
      · subst hku; simpa using h2
      · by_cases hkv : k = v
        · subst hkv; simpa using h3
        · simp [Equiv.swap_apply_of_ne_of_ne hku hkv, h1 k hku hkv]
  by_cases h1 : ∀ k, k ≠ u → k ≠ v → x k = y k <;>
    by_cases h2 : x u = y v <;> by_cases h3 : x v = y u <;> simp_all

theorem one_apply_site (u v : Fin n) (x y : Fin n → Fin d)
    (hC : ∀ k, k ≠ u → k ≠ v → x k = y k) :
    (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) x y =
      (if x u = y u then 1 else 0) * (if x v = y v then 1 else 0) := by
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ¬ (x u = y u ∧ x v = y v) := by
      rintro ⟨hu, hv⟩; apply h; funext k
      by_cases hku : k = u
      · subst hku; exact hu
      · by_cases hkv : k = v
        · subst hkv; exact hv
        · exact hC k hku hkv
    by_cases hu : x u = y u <;> by_cases hv : x v = y v <;> simp_all

/-- Swap decomposition `T_uv = (1/d) 1 + (1/2) ∑_α λ_α^{(u)} λ_α^{(v)}`. -/
theorem swap_decomp (G : GellMann d) (hd : 1 ≤ d) (u v : Fin n) (huv : u ≠ v) :
    swapOp d u v = ((d : ℂ)⁻¹) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) +
      (1 / 2 : ℂ) • ∑ α, siteOp u (G.gm α) * siteOp v (G.gm α) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, siteOp_mul_apply u v huv,
    swapOp_apply' u v huv, smul_eq_mul]
  by_cases hC : ∀ k, k ≠ u → k ≠ v → x k = y k
  · simp only [if_pos hC, one_apply_site u v x y hC]
    rw [fierz G hd (y u) (x u) (x v) (y v)]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    by_cases h1 : x u = y v <;> by_cases h2 : x v = y u <;> by_cases h3 : x u = y u <;>
      by_cases h4 : x v = y v <;> simp_all [eq_comm] <;> field_simp <;> ring
  · simp only [if_neg hC, Finset.sum_const_zero, mul_zero, add_zero]
    rw [Matrix.one_apply, if_neg]
    · simp
    · rintro rfl; exact hC (fun k _ _ => rfl)
end G5Aux

namespace G5Aux
open MFInterchange Papers.arxiv_2607_21798

section Bridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
theorem tw_eq_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    thermalWeight H t = NormedSpace.exp ((-t) • H) := by
  rw [thermalWeight, cfc_comp_const_mul (-t) Real.exp H
    (Real.continuous_exp.continuousOn) hH.isSelfAdjoint]
  exact CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    hH.isSelfAdjoint)

theorem exp_eq_tw {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • H) = thermalWeight H t := by
  rw [tw_eq_exp hH, ← Complex.ofReal_neg, Complex.coe_smul]

theorem gibbsPow_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β s : ℝ) :
    SysBathGibbs.gibbsPow β H s =
      (((thermalPartition H β) ^ (-s) : ℝ) : ℂ) • thermalWeight H (s * β) := by
  unfold SysBathGibbs.gibbsPow
  rw [exp_eq_tw hH, exp_eq_tw hH]
  rfl

theorem kmsInner_eq [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix ι ι ℂ) : SysBathGibbs.kmsInner β H X Y = gibbsKMS H β X Y := by
  have hZ := thermalPartition_pos hH β
  unfold SysBathGibbs.kmsInner
  rw [gibbsPow_eq hH]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Real.rpow_add hZ]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, gibbsKMS,
    Complex.ofReal_inv, show (1 / 2 : ℝ) * β = β / 2 by ring]
  simp only [div_eq_inv_mul]

open scoped Matrix.Norms.Frobenius in
theorem hsNorm_eq_frob (M : Matrix ι ι ℂ) : SysBathGibbs.hsNorm M = ‖M‖ := by
  rw [SysBathGibbs.hsNorm, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  change (∑ j, ∑ i, (starRingEnd ℂ) (M i j) * M i j).re = _
  rw [Finset.sum_comm]
  simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
theorem kmsNorm_eq_frob (β : ℝ) (H X : Matrix ι ι ℂ) :
    SysBathGibbs.kmsNorm β H X =
      ‖SysBathGibbs.gibbsPow β H (1 / 4) * X * SysBathGibbs.gibbsPow β H (1 / 4)‖ :=
  hsNorm_eq_frob _

theorem kmsNorm_add_le (β : ℝ) (H X Y : Matrix ι ι ℂ) :
    SysBathGibbs.kmsNorm β H (X + Y) ≤ SysBathGibbs.kmsNorm β H X + SysBathGibbs.kmsNorm β H Y := by
  open scoped Matrix.Norms.Frobenius in
  simp only [kmsNorm_eq_frob, Matrix.mul_add, Matrix.add_mul]
  exact norm_add_le _ _

theorem kmsNorm_smul (β : ℝ) (H X : Matrix ι ι ℂ) (c : ℂ) :
    SysBathGibbs.kmsNorm β H (c • X) = ‖c‖ * SysBathGibbs.kmsNorm β H X := by
  open scoped Matrix.Norms.Frobenius in
  simp only [kmsNorm_eq_frob, Matrix.mul_smul, Matrix.smul_mul]
  exact norm_smul _ _

theorem kmsNorm_nonneg (β : ℝ) (H X : Matrix ι ι ℂ) : 0 ≤ SysBathGibbs.kmsNorm β H X :=
  Real.sqrt_nonneg _

theorem kmsNorm_sum_le {κ : Type} [Fintype κ] (β : ℝ) (H : Matrix ι ι ℂ) (A : κ → Matrix ι ι ℂ) :
    SysBathGibbs.kmsNorm β H (∑ k, A k) ≤ ∑ k, SysBathGibbs.kmsNorm β H (A k) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [SysBathGibbs.kmsNorm, SysBathGibbs.hsNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (kmsNorm_add_le β H _ _).trans (by linarith)

theorem kmsNorm_sum_sq_le {κ : Type} [Fintype κ] (β : ℝ) (H : Matrix ι ι ℂ)
    (A : κ → Matrix ι ι ℂ) :
    SysBathGibbs.kmsNorm β H (∑ k, A k) ^ 2 ≤
      Fintype.card κ * ∑ k, SysBathGibbs.kmsNorm β H (A k) ^ 2 := by
  refine (pow_le_pow_left₀ (kmsNorm_nonneg _ _ _) (kmsNorm_sum_le β H A) 2).trans ?_
  simpa only [Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => SysBathGibbs.kmsNorm β H (A k)))

open scoped ComplexOrder in
theorem kmsNorm_sq_eq [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (X : Matrix ι ι ℂ) : SysBathGibbs.kmsNorm β H X ^ 2 = (gibbsKMS H β X X).re := by
  have hZ := thermalPartition_pos hH β
  set Q := thermalWeight H (β / 4)
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS_self_eq_hilbertSchmidt, SysBathGibbs.kmsNorm, SysBathGibbs.hsNorm, gibbsPow_eq hH,
    show (1 / 4 : ℝ) * β = β / 4 by ring]
  set c : ℝ := thermalPartition H β ^ (-(1 / 4 : ℝ))
  have hc : c * c * (c * c) = (thermalPartition H β)⁻¹ := by
    simp only [c, ← Real.rpow_add hZ]; norm_num [Real.rpow_neg_one]
  have e : ((((c : ℂ) • Q) * X * ((c : ℂ) • Q))ᴴ * (((c : ℂ) • Q) * X * ((c : ℂ) • Q))).trace =
      (((c * c * (c * c) : ℝ) : ℂ)) * ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, smul_smul, Matrix.trace_smul, smul_eq_mul, map_mul]
    push_cast
    ring
  rw [e, hc]
  have hnn : 0 ≤ (((thermalPartition H β)⁻¹ : ℝ) : ℂ).re * ((Q * X * Q)ᴴ * (Q * X * Q)).trace.re := by
    have h1 := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (Q * X * Q)).trace_nonneg).1
    simp only [Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) h1
  rw [Complex.re_ofReal_mul, Real.sq_sqrt (by simpa using hnn), Complex.div_ofReal_re]
  rw [div_eq_inv_mul]

theorem bohr_as_public {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ω : ℝ) (A : Matrix ι ι ℂ) :
    bohrComponent H hH ω A = MFHeisGibbs.bohrComp hH A ω := by
  rw [HeisenbergPort.bohrComponent_subtype]
  simp only [bohrComponent, sectorComponent, PaperLib.Matrix.eigenspaceProj_def]
  rfl

theorem daviesGen_eq_dlm {k : Type} [Fintype k]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : k → Matrix ι ι ℂ) (β : ℝ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = daviesLinearMap H hH A β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype,
    daviesLinearMap_apply]
  have levels : energyLevels H hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

/-- Squared KMS norm of a commutator. -/
def Nc (H : Matrix ι ι ℂ) (β : ℝ) (A Y : Matrix ι ι ℂ) : ℝ :=
  (gibbsKMS H β (A * Y - Y * A) (A * Y - Y * A)).re

theorem Nc_nonneg [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A Y : Matrix ι ι ℂ) : 0 ≤ Nc H β A Y :=
  gibbsKMS_self_nonneg hH _ _

theorem Nc_exchange (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) (A X : Matrix ι ι ℂ) :
    (∑ ν ∈ bohrFrequencies H hH, Nc H β A (bohrComponent H hH ν X)) =
      ∑ ω ∈ bohrFrequencies H hH, Nc H β (bohrComponent H hH ω A) X := by
  simpa only [Complex.re_sum, Nc] using
    congrArg Complex.re (gibbsKMS_commutator_frequency_exchange H hH β A X)

/-- Local comparison: frequency-resolved commutators are controlled by the Davies form. -/
theorem local_comparison [Nonempty ι] {k : Type} [Fintype k] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) (Ω : ℝ) (J : k → Matrix ι ι ℂ)
    (hJ : ∀ a, (J a).IsHermitian)
    (hband : ∀ a ω, Ω < |ω| → bohrComponent H hH ω (J a) = 0) (X : Matrix ι ι ℂ) :
    ∑ a, ∑ ν ∈ bohrFrequencies H hH, Nc H β (J a) (bohrComponent H hH ν X) ≤
      2 * Real.exp (β * Ω / 2) * (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J (Equiv.refl k) (fun a => (hJ a).eq.symm) hβ X]
  simp_rw [Nc_exchange H hH β]
  have h2 : 2 * Real.exp (β * Ω / 2) * ((1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ a,
      Real.exp (-β * |ω| / 2) * (gibbsKMS H β (bohrComponent H hH ω (J a) * X -
        X * bohrComponent H hH ω (J a)) (bohrComponent H hH ω (J a) * X -
        X * bohrComponent H hH ω (J a))).re) =
      ∑ ω ∈ bohrFrequencies H hH, ∑ a, Real.exp (β * Ω / 2) *
        (Real.exp (-β * |ω| / 2) * Nc H β (bohrComponent H hH ω (J a)) X) := by
    simp only [Finset.mul_sum, Nc]; refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a _ => ?_
  by_cases hw : Ω < |ω|
  · simp [hband a ω hw, Nc, gibbsKMS]
  · rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (Nc_nonneg hH _ _ _)
    apply Real.one_le_exp_iff.mpr
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr (le_of_not_gt hw))]

/-- A jump commuting with `H` sees only the zero frequency. -/
theorem commuting_sum [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (T X : Matrix ι ι ℂ) (hT : Commute H T) :
    ∑ ν ∈ bohrFrequencies H hH, Nc H β T (bohrComponent H hH ν X) = Nc H β T X := by
  rw [Nc_exchange]
  simp_rw [commuting_bohr_eq H hH T hT]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb, Nc, gibbsKMS]
  · intro h; exact absurd (zero_mem_bohr H hH) h

/-- Dirichlet form of a single unitary swap commuting with `H`. -/
theorem swap_form {H : Matrix ι ι ℂ} (β : ℝ) (T X : Matrix ι ι ℂ) (hT : T.IsHermitian)
    (hTT : T * T = 1) (hHT : Commute H T) :
    gibbsKMS H β X (X - T * X * T) = (1 / 2 : ℂ) * gibbsKMS H β (T * X - X * T) (T * X - X * T) := by
  set R := thermalWeight H (β / 2)
  have hRT : R * T = T * R := by
    have : Commute R T := by unfold R thermalWeight; exact hHT.cfc_real _
    exact this.eq
  unfold gibbsKMS
  rw [mul_div_assoc']
  congr 1
  change (R * Xᴴ * R * (X - T * X * T)).trace =
    1 / 2 * (R * (T * X - X * T)ᴴ * R * (T * X - X * T)).trace
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT.eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have e1 : (R * (Xᴴ * (T * (R * (T * X))))).trace = (R * (Xᴴ * (R * X))).trace := by
    rw [← Matrix.mul_assoc T R, ← hRT, Matrix.mul_assoc R T, ← Matrix.mul_assoc T T, hTT,
      Matrix.one_mul]
  have e2 : (R * (Xᴴ * (T * (R * (X * T))))).trace = (R * (Xᴴ * (R * (T * (X * T))))).trace := by
    rw [← Matrix.mul_assoc T R, ← hRT, Matrix.mul_assoc R T]
  have e3 : (R * (T * (Xᴴ * (R * (T * X))))).trace = (R * (Xᴴ * (R * (T * (X * T))))).trace := by
    rw [← Matrix.mul_assoc R T, hRT, Matrix.mul_assoc T R, Matrix.trace_mul_comm T]
    simp only [Matrix.mul_assoc]
  have e4 : (R * (T * (Xᴴ * (R * (X * T))))).trace = (R * (Xᴴ * (R * X))).trace := by
    calc (R * (T * (Xᴴ * (R * (X * T))))).trace
        = ((R * (T * (Xᴴ * (R * X)))) * T).trace := by simp only [Matrix.mul_assoc]
      _ = (T * (R * (T * (Xᴴ * (R * X))))).trace := Matrix.trace_mul_comm _ _
      _ = (R * (T * (T * (Xᴴ * (R * X))))).trace := by
          rw [← Matrix.mul_assoc T R, ← hRT, Matrix.mul_assoc]
      _ = (R * (Xᴴ * (R * X))).trace := by rw [← Matrix.mul_assoc T T, hTT, Matrix.one_mul]
  rw [e1, e2, e3, e4]
  ring
end Bridge
end G5Aux

namespace G5Aux
open MFInterchange Papers.arxiv_2607_21798

section Model
variable {d n : ℕ}

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem swap_mul_self (u v : Fin n) : swapOp d u v * swapOp d u v = 1 := by
  ext x y
  rw [swapOp, perm_left]
  simp only [P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, Equiv.symm_swap,
    Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; funext k
    have := congrFun h (Equiv.swap u v k)
    simpa using this
  · rintro rfl; funext k; simp

theorem ham_comm_swap (hd : 2 ≤ d) (hn : 2 ≤ n) (u v : Fin n) :
    Commute (Ham d n) (swapOp d u v) :=
  (proposition_2_2 d n hd hn).2.2.1 (Equiv.swap u v)

theorem siteOp_conjTranspose (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  ext x y
  simp only [siteOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

theorem J_herm (G : GellMann d) (i : Fin n) (α : Fin (d ^ 2 - 1)) : (MFInterchange.J G i α).IsHermitian := by
  unfold MFInterchange.J Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, siteOp_conjTranspose, (G.herm α).eq]
  congr 1
  simp [Complex.conj_ofReal]

theorem J_mul_J (G : GellMann d) (hd : 1 ≤ d) (u v : Fin n) (α : Fin (d ^ 2 - 1)) :
    MFInterchange.J G u α * MFInterchange.J G v α = (1 / (2 * d) : ℂ) • (siteOp u (G.gm α) * siteOp v (G.gm α)) := by
  unfold MFInterchange.J
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have h2 : (0 : ℝ) ≤ 2 * d := by positivity
  have hs : ((Real.sqrt (2 * d) : ℂ)) * (Real.sqrt (2 * d) : ℂ) = 2 * d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2]; push_cast; ring
  rw [← mul_inv, hs, one_div]

theorem comm_swap_eq (G : GellMann d) (hd : 1 ≤ d) (u v : Fin n) (huv : u ≠ v) (Y : Op d n) :
    SysBathGibbs.comm (swapOp d u v) Y =
      ∑ α, (d : ℂ) • SysBathGibbs.comm (MFInterchange.J G u α * MFInterchange.J G v α) Y := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hc : ∀ α, (d : ℂ) • SysBathGibbs.comm (MFInterchange.J G u α * MFInterchange.J G v α) Y =
      (1 / 2 : ℂ) • SysBathGibbs.comm (siteOp u (G.gm α) * siteOp v (G.gm α)) Y := by
    intro α
    rw [J_mul_J G hd]
    simp only [SysBathGibbs.comm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul]
    congr 1
    field_simp
  simp only [hc]
  rw [swap_decomp G hd u v huv]
  simp only [SysBathGibbs.comm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Finset.sum_mul, Finset.mul_sum, ← Finset.smul_sum,
    Finset.sum_sub_distrib, smul_sub]
  abel


theorem Nc_eq {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) (A Y : Matrix ι ι ℂ) :
    Nc H β A Y = SysBathGibbs.kmsNorm β H (SysBathGibbs.comm A Y) ^ 2 :=
  (kmsNorm_sq_eq hH β _).symm

theorem pair_bound (G : GellMann d) (hd : 2 ≤ d) (β Γ : ℝ) (hβ : 0 < β)
    (hΓ : ∀ i α, modNorm β (Ham d n) (MFInterchange.J G i α) ≤ Γ) (u v : Fin n) (huv : u ≠ v)
    (Y : Op d n) :
    Nc (Ham d n) β (swapOp d u v) Y ≤ 2 * Γ ^ 2 * ((d : ℝ) ^ 2 * (d ^ 2 - 1 : ℕ)) *
      ∑ α, (Nc (Ham d n) β (MFInterchange.J G u α) Y + Nc (Ham d n) β (MFInterchange.J G v α) Y) := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hH := Ham_isHermitian d n
  simp only [Nc_eq hH]
  rw [comm_swap_eq G (by omega) u v huv]
  refine (kmsNorm_sum_sq_le β _ _).trans ?_
  simp only [kmsNorm_smul, mul_pow, Complex.norm_natCast, Fintype.card_fin]
  rw [← Finset.mul_sum]
  have h3 : ∀ α, SysBathGibbs.kmsNorm β (Ham d n)
      (SysBathGibbs.comm (MFInterchange.J G u α * MFInterchange.J G v α) Y) ^ 2 ≤
      2 * Γ ^ 2 * (SysBathGibbs.kmsNorm β (Ham d n) (SysBathGibbs.comm (MFInterchange.J G u α) Y) ^ 2 +
        SysBathGibbs.kmsNorm β (Ham d n) (SysBathGibbs.comm (MFInterchange.J G v α) Y) ^ 2) :=
    fun α => lemma_G_3 (Ham d n) hH β hβ _ _ Y Γ (hΓ u α) (hΓ v α)
  have hs := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h3 α
  rw [← Finset.mul_sum] at hs
  have hpos : (0 : ℝ) ≤ ((d ^ 2 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 := by positivity
  calc ((d ^ 2 - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2 * ∑ α, SysBathGibbs.kmsNorm β (Ham d n)
        (SysBathGibbs.comm (MFInterchange.J G u α * MFInterchange.J G v α) Y) ^ 2)
      = (((d ^ 2 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) * ∑ α, SysBathGibbs.kmsNorm β (Ham d n)
        (SysBathGibbs.comm (MFInterchange.J G u α * MFInterchange.J G v α) Y) ^ 2 := by ring
    _ ≤ (((d ^ 2 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) * (2 * Γ ^ 2 * ∑ α,
        (SysBathGibbs.kmsNorm β (Ham d n) (SysBathGibbs.comm (MFInterchange.J G u α) Y) ^ 2 +
        SysBathGibbs.kmsNorm β (Ham d n) (SysBathGibbs.comm (MFInterchange.J G v α) Y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hs hpos
    _ = _ := by ring

theorem gK_smul {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)
    (X Y : Matrix ι ι ℂ) (c : ℂ) : gibbsKMS H β X (c • Y) = c * gibbsKMS H β X Y := by
  unfold gibbsKMS
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem gK_neg {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)
    (X Y : Matrix ι ι ℂ) : gibbsKMS H β X (-Y) = -gibbsKMS H β X Y := by
  unfold gibbsKMS
  rw [Matrix.mul_neg, Matrix.trace_neg, neg_div]

theorem gK_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)
    (X : Matrix ι ι ℂ) (s : Finset κ) (Y : κ → Matrix ι ι ℂ) :
    gibbsKMS H β X (∑ k ∈ s, Y k) = ∑ k ∈ s, gibbsKMS H β X (Y k) := by
  unfold gibbsKMS
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div]

theorem gK_ite {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)
    (X Y : Matrix ι ι ℂ) (p : Prop) [Decidable p] :
    gibbsKMS H β X (if p then Y else 0) = if p then gibbsKMS H β X Y else 0 := by
  split_ifs
  · rfl
  · simp [gibbsKMS]

theorem LSn_apply (O : Op d n) :
    LSn d n O = ((2 : ℂ) / n) • ∑ u : Fin n, ∑ v : Fin n,
      if u < v then swapOp d u v * O * swapOp d u v - O else 0 := by
  simp only [LSn, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp [Matrix.mul_assoc]
  · rfl

theorem LSn_form (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (O : Op d n) :
    (kms β O (-(LSn d n O))).re =
      (1 / (n : ℝ)) * ∑ u : Fin n, ∑ v : Fin n,
        if u < v then Nc (Ham d n) β (swapOp d u v) O else 0 := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hH := Ham_isHermitian d n
  unfold kms
  rw [kmsInner_eq hH, LSn_apply, gK_neg, gK_smul, gK_sum]
  simp_rw [gK_sum, gK_ite]
  have e : ∀ u v : Fin n, gibbsKMS (Ham d n) β O (swapOp d u v * O * swapOp d u v - O) =
      -((1 / 2 : ℂ) * gibbsKMS (Ham d n) β (swapOp d u v * O - O * swapOp d u v)
        (swapOp d u v * O - O * swapOp d u v)) := by
    intro u v
    rw [← swap_form β (swapOp d u v) O (swapOp_isHermitian d u v) (swap_mul_self u v)
      (ham_comm_swap hd hn u v), ← gK_neg, neg_sub]
  simp_rw [e]
  rw [show (2 : ℂ) / n = ((2 / n : ℝ) : ℂ) by push_cast; ring]
  have e2 : ∀ z : Fin n → Fin n → ℂ, -(((2 / n : ℝ) : ℂ) * ∑ u, ∑ v,
      (if u < v then -((1 / 2 : ℂ) * z u v) else 0)) =
      ((1 / n : ℝ) : ℂ) * ∑ u, ∑ v, (if u < v then z u v else 0) := by
    intro z
    rw [← neg_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  refine (congrArg Complex.re (e2 _)).trans ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

theorem Lloc_eq (G : GellMann d) (β : ℝ) (O : Op d n) :
    Lloc G β n O = hamiltonianDavies (Ham d n) (Ham_isHermitian d n)
      (fun p : Fin n × Fin (d ^ 2 - 1) => MFInterchange.J G p.1 p.2) β O := by
  unfold Lloc LlocW
  rw [daviesGen_eq_dlm, daviesLinearMap_apply]

theorem Lloc_form_eq (hd : 2 ≤ d) (G : GellMann d) (β : ℝ) (O : Op d n) :
    (kms β O (-(Lloc G β n O))).re = (gibbsKMS (Ham d n) β O (-hamiltonianDavies (Ham d n)
      (Ham_isHermitian d n) (fun p : Fin n × Fin (d ^ 2 - 1) => MFInterchange.J G p.1 p.2) β O)).re := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  unfold kms
  rw [kmsInner_eq (Ham_isHermitian d n), Lloc_eq]

theorem Lloc_form_nonneg (hd : 2 ≤ d) (G : GellMann d) {β : ℝ} (hβ : 0 ≤ β) (O : Op d n) :
    0 ≤ (kms β O (-(Lloc G β n O))).re := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  rw [Lloc_form_eq hd]
  exact daviesEnergy_nonneg _ _ _ (Equiv.refl _)
    (fun p => (J_herm G p.1 p.2).eq.symm) hβ O

theorem local_part (hd : 2 ≤ d) (G : GellMann d) {β : ℝ} (hβ : 0 ≤ β)
    (hband : ∀ (i : Fin n) (α : Fin (d ^ 2 - 1)) (ω : ℝ), (d : ℝ) + 1 < |ω| →
      MFHeisGibbs.bohrComp (Ham_isHermitian d n) (MFInterchange.J G i α) ω = 0) (O : Op d n) :
    ∑ i, ∑ α, ∑ ν ∈ bohrFrequencies (Ham d n) (Ham_isHermitian d n),
        Nc (Ham d n) β (MFInterchange.J G i α) (bohrComponent (Ham d n) (Ham_isHermitian d n) ν O) ≤
      2 * Real.exp (β * ((d : ℝ) + 1) / 2) * (kms β O (-(Lloc G β n O))).re := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  rw [Lloc_form_eq hd, ← Fintype.sum_prod_type']
  refine local_comparison (Ham_isHermitian d n) hβ ((d : ℝ) + 1)
    (fun p : Fin n × Fin (d ^ 2 - 1) => MFInterchange.J G p.1 p.2)
    (fun p => J_herm G p.1 p.2) ?_ O
  intro p ω hω
  rw [bohr_as_public]
  exact hband p.1 p.2 ω hω

theorem pair_sum_le (f : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ u v, u < v → f u v ≤ K * (g u + g v)) :
    ∑ u, ∑ v, (if u < v then f u v else 0) ≤ K * (2 * n * ∑ i, g i) := by
  have h1 : ∑ u, ∑ v, (if u < v then f u v else 0) ≤ ∑ u : Fin n, ∑ v : Fin n, K * (g u + g v) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with h
    · exact hf u v h
    · exact mul_nonneg hK (add_nonneg (hg u) (hg v))
  refine h1.trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem swap_term_le (G : GellMann d) (hd : 2 ≤ d) (hn : 2 ≤ n) (β Γ : ℝ) (hβ : 0 < β)
    (hΓ : ∀ i α, modNorm β (Ham d n) (MFInterchange.J G i α) ≤ Γ) (u v : Fin n) (huv : u < v)
    (O : Op d n) :
    Nc (Ham d n) β (swapOp d u v) O ≤ 2 * Γ ^ 2 * ((d : ℝ) ^ 2 * (d ^ 2 - 1 : ℕ)) *
      ((∑ α, ∑ ν ∈ bohrFrequencies (Ham d n) (Ham_isHermitian d n),
        Nc (Ham d n) β (MFInterchange.J G u α) (bohrComponent (Ham d n) (Ham_isHermitian d n) ν O)) +
       (∑ α, ∑ ν ∈ bohrFrequencies (Ham d n) (Ham_isHermitian d n),
        Nc (Ham d n) β (MFInterchange.J G v α) (bohrComponent (Ham d n) (Ham_isHermitian d n) ν O))) := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  rw [← commuting_sum (Ham_isHermitian d n) β _ O (ham_comm_swap hd hn u v)]
  refine (Finset.sum_le_sum fun ν _ => pair_bound G hd β Γ hβ hΓ u v (ne_of_lt huv) _).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_add_distrib]

theorem main_bound (G : GellMann d) (hd : 2 ≤ d) (hn : 2 ≤ n) (β Cd : ℝ) (hβ : 0 < β)
    (hCd : ∀ (i : Fin n) (α : Fin (d ^ 2 - 1)),
      (∀ ω : ℝ, (d : ℝ) + 1 < |ω| → MFHeisGibbs.bohrComp (Ham_isHermitian d n)
        (MFInterchange.J G i α) ω = 0) ∧
      modNorm β (Ham d n) (MFInterchange.J G i α) ≤ Cd * Real.exp (β * ((d : ℝ) + 1) / 4))
    (O : Op d n) :
    (kms β O (-(LSn d n O))).re ≤
      8 * ((d : ℝ) ^ 2 * (d ^ 2 - 1 : ℕ)) * Cd ^ 2 * Real.exp (((d : ℝ) + 1) * β) *
        (kms β O (-(Lloc G β n O))).re := by
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  set Γ := Cd * Real.exp (β * ((d : ℝ) + 1) / 4) with hΓdef
  set K := 2 * Γ ^ 2 * ((d : ℝ) ^ 2 * (d ^ 2 - 1 : ℕ)) with hKdef
  have hK : 0 ≤ K := by positivity
  set g : Fin n → ℝ := fun i => ∑ α, ∑ ν ∈ bohrFrequencies (Ham d n) (Ham_isHermitian d n),
    Nc (Ham d n) β (MFInterchange.J G i α) (bohrComponent (Ham d n) (Ham_isHermitian d n) ν O)
    with hgdef
  have hg : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Nc_nonneg (Ham_isHermitian d n) _ _ _
  have hps := pair_sum_le (fun u v => Nc (Ham d n) β (swapOp d u v) O) g K hK hg
    (fun u v huv => swap_term_le G hd hn β Γ hβ (fun i α => (hCd i α).2) u v huv O)
  have hloc := local_part hd G hβ.le (fun i α => (hCd i α).1) O
  rw [LSn_form hd hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hexp : Γ ^ 2 = Cd ^ 2 * Real.exp (β * ((d : ℝ) + 1) / 2) := by
    rw [hΓdef, mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (β * ((d : ℝ) + 1) / 2) * Real.exp (β * ((d : ℝ) + 1) / 2) =
      Real.exp (((d : ℝ) + 1) * β) := by rw [← Real.exp_add]; ring_nf
  calc 1 / (n : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (if u < v then Nc (Ham d n) β (swapOp d u v) O else 0)
      ≤ 1 / (n : ℝ) * (K * (2 * n * ∑ i, g i)) := mul_le_mul_of_nonneg_left hps (by positivity)
    _ = 2 * K * ∑ i, g i := by field_simp
    _ ≤ 2 * K * (2 * Real.exp (β * ((d : ℝ) + 1) / 2) * (kms β O (-(Lloc G β n O))).re) :=
        mul_le_mul_of_nonneg_left hloc (by positivity)
    _ = _ := by
        rw [hKdef, hexp, ← hexp2]; ring
end Model
end G5Aux

end

open MFInterchange G5Aux

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (G : GellMann d) (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β →
      ∀ O : Op d n, (kms β O (-(LSn d n O))).re ≤
        C₁ * Real.exp (C₂ * β) * (kms β O (-(Lloc G β n O))).re := by
  obtain ⟨Cd, hCd⟩ := lemma_G_4 d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨8 * (d : ℝ) ^ 4 * (Cd ^ 2 + 1), (d : ℝ) + 1, by positivity, by positivity, ?_⟩
  intro G n hn β hβ O
  refine (main_bound G hd hn β Cd hβ (hCd G n hn β hβ) O).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Lloc_form_nonneg hd G hβ.le O)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : ((d ^ 2 - 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub h1]; push_cast; linarith
  have h3 : (0 : ℝ) ≤ ((d ^ 2 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : (d : ℝ) ^ 2 * ((d ^ 2 - 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (d : ℝ)); nlinarith
  have h5 : 0 ≤ Cd ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul h4 (show Cd ^ 2 ≤ Cd ^ 2 + 1 by linarith) h5 (by positivity)]
