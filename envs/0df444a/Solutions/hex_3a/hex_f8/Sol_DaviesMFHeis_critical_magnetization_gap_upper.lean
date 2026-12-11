-- Prove2me | solution 1 for DaviesMFHeis.critical_magnetization_gap_upper
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:25:02.568697+00:00
-- url     : https://prove2.me/submissions/bcb523b1-eb1c-4a57-a5dd-53fa3365a0aa

/- Physical spectral-gap proof of arXiv:2607.21798 (Formal Papers, PaperLib and Tau Ceti, Apache 2.0). The mission model supplies the physical definitions. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

noncomputable section
set_option maxHeartbeats 3200000

/-! variational.KMS -/
section
/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort
end

/-! GeneratorCoordinates -/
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

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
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

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
section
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
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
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
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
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

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
section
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
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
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
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
section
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

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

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
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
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

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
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

private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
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

private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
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

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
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
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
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
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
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
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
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

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']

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

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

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
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end

/-! variational.PhysicalEnergy -/
section
/-! # The mission's generator, detailed balance and energy comparison

The formal-papers results apply after identifying the mission's energy
projectors and writing its two normalized half densities as one partition
factor multiplying the two unnormalized Gibbs weights.
-/

namespace DaviesMissionPort

open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]

/-- The two KMS inner products of the physical Hamiltonian agree exactly. -/
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]

/-- The mission's Bohr generator is the formal-papers Davies linear map for every jump family. -/
theorem missionDavies_eq {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (J : k → Matrix d d ℂ) (β : ℝ) :
    daviesGen hH (metropolis β) J = daviesLinearMap H hH J β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

private theorem spinAt_adjoint (n : ℕ) (i : Fin n × Fin 3) :
    spinAt i.1 i.2 = (spinAt i.1 i.2)ᴴ := by
  have h := (pauliAt_isHermitian i.1 i.2).smul
    (show IsSelfAdjoint (1 / 2 : ℂ) by simp [IsSelfAdjoint])
  have hspin : spinAt i.1 i.2 = (1 / 2 : ℂ) • pauliAt i.1 i.2 := by
    ext x y
    simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hspin]
  exact h.eq.symm

/-- Detailed balance of the actual mission generator at every nonnegative inverse temperature. -/
theorem Lloc_kms_symmetric (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (X Y : Op n) :
    kmsInner β (-(Lloc β n X)) Y = kmsInner β X (-(Lloc β n Y)) := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact (daviesKMS_symmetric (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ X Y).symm

/-- A stationary observable commutes with every physical jump, since its
Dirichlet energy is zero. -/
theorem spinAt_commutes_stationary {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Op n) (hA : Lloc β n A = 0) (i : Fin n) (a : Fin 3) :
    Commute (spinAt i a) A := by
  let J := fun k : Fin n × Fin 3 ↦ spinAt k.1 k.2
  simp only [Lloc, missionDavies_eq, daviesLinearMap_apply] at hA
  exact commute_jump_of_davies_eq_zero (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ A hA (i, a)

/-- Energy comparison for any observable commuting with the concrete Hamiltonian. -/
theorem physical_energy_le_local {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (X : Op n)
    (hX : Commute (Hn n) X) :
    dirichlet β (Lloc β n) X ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × Fin 3, let C := spinAt i.1 i.2 * X - X * spinAt i.1 i.2
        (kmsInner β C C).re := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [dirichlet, kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact daviesEnergy_le_of_commute (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ hX

end DaviesMissionPort
end

/-! variance.Collective -/
section
/-! # Spin commutation relations on the mission's qubit space -/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]

theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all

private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring

/-- The three commutators of the physical half-Pauli total spins. -/
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring

end DaviesPort
end

/-! variational.LocalMagnetization -/
section
/-! # Local half-Pauli algebra for the longitudinal trial observable -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])

private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num

private theorem local_commutator (i : Fin n) (a b : Fin 3) (z : ℂ)
    (h : pauli a * pauli 2 - pauli 2 * pauli a = (2 * z) • pauli b) :
    spinAt i a * Stot n 2 - Stot n 2 * spinAt i a = z • spinAt i b := by
  have hsame : pauliAt i a * pauliAt i 2 - pauliAt i 2 * pauliAt i a =
      (2 * z) • pauliAt i b := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt i a * pauliAt j 2 - pauliAt j 2 * pauliAt i a) =
      (2 * z) • pauliAt i b := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji.symm _ _).eq
    · simp
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring

/-- At a single site the two transverse spins rotate into each other and the
longitudinal spin commutes with the total magnetization. -/
theorem local_magnetization_commutators (i : Fin n) :
    spinAt i 0 * Stot n 2 - Stot n 2 * spinAt i 0 = (-Complex.I) • spinAt i 1 ∧
    spinAt i 1 * Stot n 2 - Stot n 2 * spinAt i 1 = Complex.I • spinAt i 0 ∧
    spinAt i 2 * Stot n 2 - Stot n 2 * spinAt i 2 = 0 := by
  refine ⟨local_commutator i 0 1 (-Complex.I) ?_, local_commutator i 1 0 Complex.I ?_, ?_⟩
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc]
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
  · simpa using local_commutator i 2 2 0 (by simp)

end DaviesMissionPort
end

/-! variational.Rayleigh -/
section
/-! # A Rayleigh upper bound for the mission's eigenvalue gap

Restrict the dissipation to the orthogonal complement of its kernel.
A centered nonzero test observable gives an upper bound for the lowest
eigenvalue of this restriction. That eigenvalue is nonzero and hence occurs
in the set defining the mission's extended-real gap.
-/

namespace DaviesMissionPort

open scoped InnerProductSpace

/-- A nonzero trial vector orthogonal to the stationary space bounds the mission
gap by its Rayleigh quotient, for any finite-dimensional symmetric dissipation. -/
theorem gap_le_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Module.End ℂ E) (hs : (-L).IsSymmetric)
    {x : E} (hx : x ≠ 0)
    (hK : x ∈ (LinearMap.ker (-L))ᗮ) :
    DaviesMFHeis.gap L ≤ (((inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 : ℝ) : EReal) := by
  let K := (LinearMap.ker (-L))ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → (-L) y ∈ K := by
    intro y _ v hv
    rw [← hs, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := (-L).restrict hinv
  have hS : S.IsSymmetric := hs.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  let r := ⨅ y, q y
  let T := hS.toSelfAdjoint.val
  have hq (y : {y : K // y ≠ 0}) : -‖T‖ ≤ q y :=
    (abs_le.mp (T.rayleighQuotient_le_norm y)).1
  have hle : r ≤ (inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 :=
    ciInf_le (f := q) ⟨-‖T‖, by rintro _ ⟨z, rfl⟩; exact hq z⟩
      ⟨⟨x, hK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩
  have heig : Module.End.HasEigenvalue S (r : ℂ) := hS.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
  have hev : (-L) v = (r : ℂ) • (v : E) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hr₀ : r ≠ 0 := by
    intro hr
    have hker : (v : E) ∈ LinearMap.ker (-L) := by simpa [hr, LinearMap.mem_ker] using hev
    exact hvne (inner_self_eq_zero.mp (v.property v hker))
  have hmem : -(r : ℂ) ∈ DaviesMFHeis.eigsOn L ⊤ \ {0} := by
    refine ⟨⟨v, by simp, hvne, ?_⟩, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr₀)⟩
    simpa using congrArg Neg.neg hev
  calc
    DaviesMFHeis.gap L ≤ ((-(-(r : ℂ)).re : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
    _ = (r : EReal) := by simp
    _ ≤ _ := by exact_mod_cast hle

end DaviesMissionPort
end

/-! variational.Magnetization -/
section
/-! # Rayleigh upper bound with the mission's Gibbs inner product

The spectral gap is defined from eigenvalues of the generator. This lemma
bounds it using the actual Gibbs Dirichlet form of a centered observable.
-/

namespace DaviesMissionPort

open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace

/-- The Dirichlet quotient of a nonzero observable orthogonal to the kernel
bounds the mission's extended-real gap from above. -/
theorem gap_le_dirichlet {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-(L X)) Y = kmsInner β X (-(L Y)))
    {X : Op n} (hx : X ≠ 0) (hcent : ∀ A, L A = 0 → kmsInner β A X = 0) :
    gap L ≤ ((dirichlet β L X / kmsNormSq β X : ℝ) : EReal) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have hs' : (-L).IsSymmetric := hs
  have hK : X ∈ (LinearMap.ker (-L))ᗮ := by
    intro A hA
    exact hcent A (by simpa using LinearMap.mem_ker.mp hA)
  have hbound := gap_le_rayleigh L hs' hx hK
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)] at hbound
  change gap L ≤ (((kmsInner β (-(L X)) X).re / (kmsInner β X X).re : ℝ) : EReal) at hbound
  rw [hs] at hbound
  exact hbound

/-- The critical magnetization estimate after Dirichlet energy, KMS variance and
stationary-space orthogonality have been verified for the physical model. -/
theorem critical_gap_of_magnetization {n : ℕ} (hn : 0 < n)
    (hs : ∀ X Y, kmsInner 2 (-(Lloc 2 n X)) Y = kmsInner 2 X (-(Lloc 2 n Y)))
    (hcent : ∀ A, Lloc 2 n A = 0 → kmsInner 2 A (Stot n 2) = 0)
    (henergy : dirichlet 2 (Lloc 2 n) (Stot n 2) ≤ n / 4)
    (hvariance : (n : ℝ) * Real.sqrt n / 12288 ≤ kmsNormSq 2 (Stot n 2)) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt := Real.sqrt_pos.mpr hn₀
  have hnorm : 0 < kmsNormSq 2 (Stot n 2) := lt_of_lt_of_le (by positivity) hvariance
  have hx : Stot n 2 ≠ 0 := by
    intro hx
    simp [hx, kmsNormSq, kmsInner] at hnorm
  refine (gap_le_dirichlet 2 (Lloc 2 n) hs hx hcent).trans ?_
  apply EReal.coe_le_coe_iff.mpr
  apply (div_le_div_iff₀ hnorm hsqrt).mpr
  calc
    dirichlet 2 (Lloc 2 n) (Stot n 2) * Real.sqrt n ≤ (n / 4 : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right henergy hsqrt.le
    _ ≤ 3072 * kmsNormSq 2 (Stot n 2) := by linarith

end DaviesMissionPort
end

/-! variational.Centered -/
section
/-! # Gibbs centering in the mission's Rayleigh bound -/

namespace DaviesMissionPort

open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder

/-- Normalization of the actual physical Gibbs state. -/
theorem trace_gibbs (β : ℝ) (n : ℕ) : (rhoPow β 1 n).trace = 1 := by
  let W := NormedSpace.exp ((-(β : ℂ)) • Hn n)
  have hW : W.IsHermitian := (Hn_isHermitian n).smul
    (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint]) |>.exp
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  have ht : ((partition β n : ℝ) : ℂ) = W.trace :=
    Complex.conj_eq_iff_re.mp hstar
  simp only [rhoPow, one_mul, Real.rpow_neg_one, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_inv]
  change (partition β n : ℂ)⁻¹ * W.trace = 1
  rw [← ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos n β).ne')]

/-- Multiplication of the two half densities recovers the normalized Gibbs state. -/
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl

/-- The KMS pairing with the identity is Gibbs expectation. -/
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]

/-- Under detailed balance and scalar fixed observables, the mission's spectral
gap is bounded by its precise Dirichlet form divided by Gibbs variance. -/
theorem gap_le_dirichlet_div_variance {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-(L X)) Y = kmsInner β X (-(L Y)))
    (hk : ∀ A, L A = 0 ↔ ∃ c : ℂ, A = c • (1 : Op n))
    (X : Op n) (hvar : 0 < gibbsVar β X) :
    gap L ≤ ((dirichlet β L X / gibbsVar β X : ℝ) : EReal) := by
  let m := (rhoPow β 1 n * X).trace
  let Y := X - m • (1 : Op n)
  have hY : Y ≠ 0 := by
    intro hy
    change 0 < kmsNormSq β Y at hvar
    simp [hy, kmsNormSq, kmsInner] at hvar
  have hOne : L 1 = 0 := (hk 1).mpr ⟨1, by simp⟩
  have hLY : L Y = L X := by simp [Y, hOne]
  have hOneY : kmsInner β (1 : Op n) Y = 0 := by
    rw [kmsInner_one]
    simp [Y, m, Matrix.mul_sub, trace_gibbs]
  have hcent (A : Op n) (hA : L A = 0) : kmsInner β A Y = 0 := by
    obtain ⟨c, rfl⟩ := (hk A).mp hA
    simpa [kmsInner] using congrArg (fun z : ℂ ↦ star c * z) hOneY
  have hOneLX : kmsInner β (1 : Op n) (-(L X)) = 0 := by
    rw [← hs, hOne]
    simp [kmsInner]
  have henergy : dirichlet β L Y = dirichlet β L X := by
    simp only [dirichlet, hLY]
    have heq : kmsInner β Y (-(L X)) = kmsInner β X (-(L X)) -
        star m * kmsInner β (1 : Op n) (-(L X)) := by
      simp [Y, kmsInner, Matrix.mul_sub, Matrix.sub_mul]
      ring
    rw [heq, hOneLX, mul_zero, sub_zero]
  change gap L ≤ ((dirichlet β L X / kmsNormSq β Y : ℝ) : EReal)
  simpa only [henergy] using gap_le_dirichlet β L hs hY hcent

end DaviesMissionPort
end

/-! variance.PhysicalMoment -/
section
/-! # The physical magnetization variance is one third of the Casimir expectation -/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis

private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel

/-- The total-spin Casimir commutes with every total spin component. -/
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz

/-- Any Gibbs density power commutes with each collective spin. -/
theorem rhoPow_commutes_Stot (n : ℕ) (β u : ℝ) (a : Fin 3) :
    Commute (rhoPow β u n) (Stot n a) := by
  have h : Commute (Hn n) (Stot n a) := (casimir_commutes n a).smul_left _
  exact ((h.smul_left _).exp_left).smul_left _

private theorem trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]

private theorem trace_sq_eq {d : Type*} [Fintype d] [DecidableEq d] (W X Y Z : Matrix d d ℂ)
    (hw : Commute W X) (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    (W * Y ^ 2).trace = (W * Z ^ 2).trace := by
  have h := trace_commutator W X (Y * Z) hw
  have hbr : X * (Y * Z) - (Y * Z) * X = Complex.I • (Z ^ 2 - Y ^ 2) := by
    calc
      _ = (X * Y - Y * X) * Z - Y * (Z * X - X * Z) := by noncomm_ring
      _ = _ := by rw [hxy, hzx, smul_mul_assoc, mul_smul_comm, smul_sub, pow_two, pow_two]
  rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [mul_sub, trace_sub, sub_eq_zero] at hz
  exact hz.symm

/-- The magnetization is centered in the mission's actual Gibbs state. -/
theorem trace_gibbs_Stot_z (n : ℕ) (β : ℝ) : (rhoPow β 1 n * Stot n 2).trace = 0 := by
  have h := trace_commutator _ _ (Stot n 1) (rhoPow_commutes_Stot n β 1 0)
  rw [(Stot_commutators n).1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

theorem trace_gibbs_casimir (n : ℕ) (β : ℝ) :
    (rhoPow β 1 n * S2tot n).trace = 3 * (rhoPow β 1 n * (Stot n 2) ^ 2).trace := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  have hy := trace_sq_eq _ _ _ _ (rhoPow_commutes_Stot n β 1 0) hxy hzx
  have hx := trace_sq_eq _ _ _ _ (rhoPow_commutes_Stot n β 1 1) hyz hxy
  rw [S2tot, Fin.sum_univ_three, mul_add, mul_add, trace_add, trace_add]
  simp only [← pow_two, ← hx, hy]
  ring

/-- Magnetization variance as a trace of the actual Casimir with the actual
normalized Gibbs state. This holds at every finite temperature and every size. -/
theorem gibbsVar_Stot_z (n : ℕ) (β : ℝ) :
    gibbsVar β (Stot n 2) = (rhoPow β 1 n * S2tot n).trace.re / 3 := by
  rw [gibbsVar, trace_gibbs_Stot_z, zero_smul, sub_zero, kmsNormSq, kmsInner,
    (Stot_isHermitian n 2).eq, mul_assoc (rhoPow β (1/2) n) (Stot n 2),
    ← (rhoPow_commutes_Stot n β (1/2) 2).eq, ← mul_assoc, DaviesMissionPort.rhoHalf_sq,
    mul_assoc, ← pow_two, trace_gibbs_casimir]
  simp [Complex.mul_re]

end DaviesPort
end

/-! variational.EnergyBound -/
section
/-! # Energy and stationarity of the magnetization trial observable -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix ComplexOrder ComplexConjugate

private theorem trace_alternating_le {d : Type*} [Fintype d] [DecidableEq d]
    {W S : Matrix d d ℂ} (hW : W.IsHermitian) (hS : S.IsHermitian) :
    (W * S * W * S).trace.re ≤ (W ^ 2 * S ^ 2).trace.re := by
  let U := W * S
  let V := S * W
  have hUV : Uᴴ = V := by simp [U, V, hS.eq, hW.eq]
  have hVU : Vᴴ = U := by simp [U, V, hS.eq, hW.eq]
  have hp : 0 ≤ ((U - V)ᴴ * (U - V)).trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (U - V)).trace_nonneg).1
  have hVV : (V * V).trace = (U * U).trace := by
    dsimp [U, V]
    rw [mul_assoc S W (S * W), Matrix.trace_mul_comm S _]
    simp only [mul_assoc]
  have hUVsq : (U * V).trace = (W ^ 2 * S ^ 2).trace := by
    dsimp [U, V]
    rw [← mul_assoc, Matrix.trace_mul_comm _ W]
    simp only [pow_two, mul_assoc]
  rw [conjTranspose_sub, hUV, hVU, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm V U, hVV, hUVsq, Complex.sub_re, Complex.sub_re, Complex.sub_re] at hp
  change ((W * S) * W * S).trace.re ≤ _
  rw [mul_assoc (W * S)]
  change (U * U).trace.re ≤ _
  linarith

theorem local_kms_le_quarter {n : ℕ} (β : ℝ) (i : Fin n) (a : Fin 3) :
    (kmsInner β (spinAt i a) (spinAt i a)).re ≤ 1 / 4 := by
  let R := rhoPow β (1/2) n
  have hr : R ^ 2 = rhoPow β 1 n := by rw [pow_two]; exact rhoHalf_sq ..
  have h := trace_alternating_le (rhoPow_posDef n β (1/2)).isHermitian (localSpin_hermitian i a)
  change (_ : ℝ) ≤ (R ^ 2 * (spinAt i a) ^ 2).trace.re at h
  rw [hr, localSpin_sq, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul, trace_gibbs] at h
  rw [kmsInner, (localSpin_hermitian i a).eq]
  simpa using h

private theorem kmsInner_phase_self {n : ℕ} (β : ℝ) (M : Op n) (z : ℂ) (hz : conj z * z = 1) :
    kmsInner β (z • M) (z • M) = kmsInner β M M := by
  have hz' : z * star z = 1 := (mul_comm z _).trans hz
  simp only [kmsInner, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← mul_assoc, hz', one_mul]

/-- Sharp version of Lemma 3.22 for the mission's physical generator and KMS form. -/
theorem dirichlet_Stot_le_quarter (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    dirichlet β (Lloc β n) (Stot n 2) ≤ n / 4 := by
  have hH : Commute (Hn n) (Stot n 2) := (DaviesPort.casimir_commutes n 2).smul_left _
  refine (physical_energy_le_local hβ (Stot n 2) hH).trans ?_
  rw [Fintype.sum_prod_type]
  let C (i : Fin n) (a : Fin 3) := spinAt i a * Stot n 2 - Stot n 2 * spinAt i a
  have hi (i : Fin n) : ∑ a : Fin 3, (kmsInner β (C i a) (C i a)).re ≤ 1 / 2 := by
    dsimp only [C]
    obtain ⟨hx, hy, hz⟩ := local_magnetization_commutators i
    rw [Fin.sum_univ_three, hx, hy, hz, kmsInner_phase_self _ _ _ (by simp),
      kmsInner_phase_self _ _ _ (by simp)]
    have hzero : kmsInner β (0 : Op n) 0 = 0 := by simp [kmsInner]
    rw [hzero, Complex.zero_re, add_zero]
    linarith [local_kms_le_quarter β i 0, local_kms_le_quarter β i 1]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change 1 / 2 * ∑ i, ∑ a, (kmsInner β (C i a) (C i a)).re ≤ (n : ℝ) / 4
  linarith

/-- Stationary observables are orthogonal to longitudinal magnetization by its
commutator representation. This also works before identifying the whole kernel. -/
theorem stationary_orthogonal_Stot_z {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Op n) (hA : Lloc β n A = 0) : kmsInner β A (Stot n 2) = 0 := by
  let S := Stot n 0
  let R := rhoPow β (1 / 2) n
  let W := R * Aᴴ * R
  have hsum : S = ∑ i : Fin n, spinAt i 0 := by simp [S, Stot, spinAt_eq_half, Finset.smul_sum]
  have hs : Commute S A := hsum ▸ Commute.sum_left _ _ _ (fun i _ ↦ spinAt_commutes_stationary hβ A hA i 0)
  have hAd : Commute Aᴴ S := by
    have hS : Sᴴ = S := (Stot_isHermitian n 0).eq
    change Aᴴ * S = S * Aᴴ
    simpa only [Matrix.conjTranspose_mul, hS] using congrArg Matrix.conjTranspose hs.eq
  have hR : Commute R S := DaviesPort.rhoPow_commutes_Stot n β (1/2) 0
  have hW : Commute W S := (hR.mul_left hAd).mul_left hR
  have h : (W * (S * Stot n 1 - Stot n 1 * S)).trace = 0 := by
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W _ S, ← hW.eq, sub_self]
  change (_ * (Stot n 0 * Stot n 1 - Stot n 1 * Stot n 0)).trace = 0 at h
  rw [(DaviesPort.Stot_commutators n).1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Only the physical critical variance remains to bound the physical spectral gap. -/
theorem critical_gap_of_variance {n : ℕ} (hn : 0 < n)
    (hvariance : (n : ℝ) * Real.sqrt n / 12288 ≤ kmsNormSq 2 (Stot n 2)) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) :=
  critical_gap_of_magnetization hn (Lloc_kms_symmetric n (by norm_num))
    (stationary_orthogonal_Stot_z (by norm_num)) (dirichlet_Stot_le_quarter n (by norm_num))
    hvariance

end DaviesMissionPort
end

/-! variational.UpperBounds -/
section
/-! # Noncritical and critical upper bounds on the physical gap

All inequalities below use the platform definitions. The two variance estimates
in the noncritical bound are exactly those of the mission's Lemma 3.23.
-/

namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix

private theorem gibbsVar_Stot_eq_norm (n : ℕ) (β : ℝ) :
    gibbsVar β (Stot n 2) = kmsNormSq β (Stot n 2) := by
  rw [gibbsVar, DaviesPort.trace_gibbs_Stot_z]
  simp

theorem gap_le_magnetization_quotient (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hv : 0 < gibbsVar β (Stot n 2)) :
    gap (Lloc β n) ≤ ((dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) : ℝ) : EReal) := by
  rw [gibbsVar_Stot_eq_norm] at hv ⊢
  have hx : Stot n 2 ≠ 0 := by
    intro hx
    simp [hx, kmsNormSq, kmsInner] at hv
  exact gap_le_dirichlet β (Lloc β n) (Lloc_kms_symmetric n hβ) hx
    (stationary_orthogonal_Stot_z hβ)

/-- The critical variance in the form obtained from sector multiplicities
implies the critical gap for the mission's full generator. -/
theorem critical_gap_of_gibbsVar {n : ℕ} (hn : 0 < n)
    (hv : (n : ℝ) ^ (3 / 2 : ℝ) / 12288 ≤ gibbsVar 2 (Stot n 2)) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) := by
  rw [gibbsVar_Stot_eq_norm] at hv
  apply critical_gap_of_variance hn
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by exact_mod_cast hn.ne'),
    ← Real.sqrt_eq_rpow, mul_comm] at hv
  exact hv

/-- The precise public Theorem 3.21 follows from the two clauses of public Lemma
3.23. Both regimes use the same positive constant, independently of inverse temperature. -/
theorem upper_bounds_of_variance
    (hvar : ∃ v > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∀ β : ℝ, 2 < β → v * (1 / 2 - 1 / β) ^ 2 * (n : ℝ) ^ 2 ≤ gibbsVar β (Stot n 2)) ∧
      (∀ β : ℝ, 0 ≤ β → β < 2 → v * n ≤ gibbsVar β (Stot n 2))) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≠ 2 →
      gap (Lloc β n) ≤
          ((dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) : ℝ) : EReal) ∧
      (β < 2 → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤ c) ∧
      (2 < β → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤
        (n : ℝ)⁻¹ * (c * β ^ 2 / (β - 2) ^ 2)) := by
  obtain ⟨v, hv, h⟩ := hvar
  refine ⟨v⁻¹, inv_pos.mpr hv, fun n hn β hβ hne ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he := dirichlet_Stot_le_quarter n hβ
  rcases lt_or_gt_of_ne hne with hhot | hcold
  · have hl := (h n hn).2 β hβ hhot
    have hpos := lt_of_lt_of_le (mul_pos hv hn') hl
    refine ⟨gap_le_magnetization_quotient n hβ hpos, fun _ ↦ ?_, fun hh ↦ (not_lt_of_gt hh hhot).elim⟩
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ (n : ℝ) := by linarith
      _ = v⁻¹ * (v * (n : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hv.le)
  · have hb : 0 < β := by linarith
    have hd : 0 < β - 2 := by linarith
    have heq : 1 / 2 - 1 / β = (β - 2) / (2 * β) := by field_simp
    have hl := (h n hn).1 β hcold
    rw [heq] at hl
    have hpos := lt_of_lt_of_le (show 0 < v * ((β - 2) / (2 * β)) ^ 2 * (n : ℝ) ^ 2 by positivity) hl
    refine ⟨gap_le_magnetization_quotient n hβ hpos, fun hh ↦ (not_lt_of_gt hcold hh).elim, fun _ ↦ ?_⟩
    apply (div_le_iff₀ hpos).mpr
    refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity)))
    field_simp
    ring

end DaviesMissionPort
end

/-! variance.SectorWeights -/
section
/-! # Gibbs weights on the mission's spin projectors

The exponential of the physical Hamiltonian acts by a scalar on the spin
projector. Taking its trace gives the sector's Gibbs mass, with its actual
matrix multiplicity, for all real temperatures and all spin labels.
-/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator

theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *

/-- Distinct Casimir values give orthogonal physical spin projections. -/
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]

/-- Absorption of a physical spin projection by the Casimir. -/
theorem casimir_mul_Pi (n : ℕ) (s : ℝ) :
    S2tot n * Pi n s = (s * (s + 1)) • Pi n s := by
  rw [spinProj_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ (S2tot n) (S2tot_isHermitian n).isSelfAdjoint]
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = s * (s + 1) <;> simp [h]

private theorem gibbs_exp_casimir (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = cfc (fun x : ℝ ↦ Real.exp ((t / n) * x)) (S2tot n) := by
  rw [cfc_comp_const_mul (t / n) Real.exp (S2tot n) Real.continuous_exp.continuousOn
    (S2tot_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (t / n))).smul
    (S2tot_isHermitian n).isSelfAdjoint)]
  congr 1
  change -(t : ℂ) • ((-(n : ℂ)⁻¹) • S2tot n) = (t / n) • S2tot n
  rw [smul_smul, neg_mul_neg, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- The physical density matrix acts on a spin sector by its Boltzmann
weight divided by the partition function. This statement also applies to
spectral powers of the density matrix. -/
theorem rhoPow_mul_Pi (β a : ℝ) (n : ℕ) (s : ℝ) :
    rhoPow β a n * Pi n s =
      (partition β n ^ (-a) * Real.exp ((a * β / n) * (s * (s + 1))) : ℝ) • Pi n s := by
  rw [rhoPow, Matrix.smul_mul, gibbs_exp_casimir, spinProj_eq_cfc, Complex.coe_smul]
  rw [mul_smul]
  congr 1
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, Set.indicator]

/-- The exact Gibbs probability of the spin label, expressed using the
trace of the mission's spectral projector for its degeneracy. -/
theorem gibbsMass_Pi (β : ℝ) (n : ℕ) (s : ℝ) :
    (rhoPow β 1 n * Pi n s).trace =
      ((Real.exp (-β * energy n s) / partition β n : ℝ) : ℂ) * (Pi n s).trace := by
  rw [rhoPow_mul_Pi, Matrix.trace_smul, Complex.real_smul]
  congr 2
  rw [one_mul, Real.rpow_neg_one]
  unfold energy
  rw [div_eq_mul_inv (Real.exp _), mul_comm ((partition β n)⁻¹)]
  congr 2
  ring

private theorem trace_spin_cfc (n : ℕ) (f : ℝ → ℝ) :
    (cfc f (S2tot n)).trace = ((∑ i, f ((S2tot_isHermitian n).eigenvalues i) : ℝ) : ℂ) := by
  rw [(S2tot_isHermitian n).cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

/-- The finite partition function in terms of all Casimir eigenvalues, counted
with their actual multiplicities. -/
theorem partition_eq_casimir_sum (β : ℝ) (n : ℕ) :
    partition β n = ∑ i, Real.exp ((β / n) * (S2tot_isHermitian n).eigenvalues i) := by
  rw [partition, gibbs_exp_casimir, trace_spin_cfc, Complex.ofReal_re]

/-- Exact eigenvalue expression for the physical Casimir expectation, prior to
grouping repeated eigenvalues by spin. -/
theorem gibbs_casimir_eq_eigenvalue_sum (β : ℝ) (n : ℕ) :
    (rhoPow β 1 n * S2tot n).trace.re =
      (∑ i, Real.exp ((β / n) * (S2tot_isHermitian n).eigenvalues i) *
        (S2tot_isHermitian n).eigenvalues i) / partition β n := by
  have h (f : ℝ → ℝ) : cfc f (S2tot n) * S2tot n = cfc (fun x ↦ f x * x) (S2tot n) := by
    rw [cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _), cfc_id' ℝ _ (S2tot_isHermitian n).isSelfAdjoint]
  rw [rhoPow, Matrix.smul_mul, one_mul, gibbs_exp_casimir, h, Matrix.trace_smul, smul_eq_mul,
    trace_spin_cfc, ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_neg_one, mul_comm ((partition β n)⁻¹), div_eq_mul_inv _ (partition β n)]

end DaviesPort
end

/-! Papers.arxiv_2607_21798.SectorDimension -/
section
/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-!
# Spin-sector weights in Appendix D.1

Set `k = n/2 - s` and `j = 2s`. Then `n = 2k + j` and every pair of
natural numbers gives an admissible spin, including both parities of the system size.
-/

namespace Papers.arxiv_2607_21798

section

/-- The multiplicity in Theorem 2.2(iii), written in integer spin coordinates. -/
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k

/-- A uniform formula including the one-dimensional symmetric sector at `k=0`. -/
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]

/-- The product of the two dimensions in Theorem 2.2(ii–iii). -/
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j

/-- The dimension counts one spin multiplet per multiplicity-space dimension. -/
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]

/-- Equation (D.13) in integer spin coordinates. Multiplication by the positive
denominator also expresses the identity exactly over the natural numbers. -/
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring

/-- Exact real-valued version of the spin-sector dimension formula. -/
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h

/-- At maximal spin, the symmetric sector has dimension `n+1`. -/
theorem spinSectorDimension_max (n : ℕ) : spinSectorDimension 0 n = n + 1 := by
  simp [spinSectorDimension, spinMultiplicity]

/-- The printed reciprocal comparison in the proof of the dimension estimate
fails at the valid pair `n=2, s=0`; both denominators are positive. -/
theorem printed_spin_smoothing_counterexample :
    ¬ (1 / (((2 : ℝ) / 2 + 0) * (2 / 2 - 0)) ≤ 2 / ((2 / 2) ^ 2 - 0 ^ 2 + 2)) := by
  norm_num

/-- For interior spins both `a=n/2-s` and `b=n/2+s` are at least one.
Replacing `ab` by `ab+n` costs at most a factor of three in the reciprocal. -/
theorem spin_reciprocal_smoothing {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a * b + (a + b)) ≤ 1 / (a * b) ∧
      1 / (a * b) ≤ 3 / (a * b + (a + b)) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hp : 0 < a * b := mul_pos hap hbp
  have hq : 0 < a * b + (a + b) := by positivity
  constructor
  · exact one_div_le_one_div_of_le hp (by linarith)
  · rw [div_le_div_iff₀ hp hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hbp.le, mul_nonneg (sub_nonneg.mpr hb) hap.le]

/-- The best universal factor is attained at `n=2, s=0`. -/
theorem spin_reciprocal_smoothing_sharp {C : ℝ}
    (h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 / (a * b) ≤ C / (a * b + (a + b))) :
    3 ≤ C := by
  have hh := h 1 1 le_rfl le_rfl
  norm_num at hh
  linarith

/-- The corrected unscaled denominator gives precisely the printed denominator
in the statement of the dimension estimate. -/
theorem spin_scaled_smoothing {n s : ℝ} (hn : 0 < n) :
    1 - (2 * s / n) ^ 2 + 4 / n =
      (4 / n ^ 2) * ((n / 2 - s) * (n / 2 + s) + n) := by
  field_simp
  ring

/-- At maximal spin the corrected square-root factor is exactly one. -/
theorem spin_smoothed_endpoint {n : ℝ} (hn : 0 < n) :
    Real.sqrt (n / ((n / 2) ^ 2 - (n / 2) ^ 2 + n)) = 1 := by
  simp [hn.ne']

/-- The uncorrected square-root factor has no uniform upper bound at maximal
spin, where the binomial coefficient is identically one. -/
theorem printed_spin_endpoint_unbounded (C : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ C < Real.sqrt (n / (((n : ℝ) / 2) ^ 2 - (n / 2) ^ 2 + 2)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
  refine ⟨2 * m ^ 2, ?_, ?_⟩
  · have hm' : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hm'' : 1 < m := by exact_mod_cast hm'
    nlinarith
  · simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_self, zero_add,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.sqrt_sq (Nat.cast_nonneg _)]
    exact lt_of_le_of_lt (le_max_left _ _) hm

/-- The multiplicity difference is positive in every admissible sector. -/
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega

/-- Explicit uniform constants in the last comparison of (D.20). -/
theorem spin_dimension_prefactor_bounds {n s : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hsn : s ≤ n / 2) :
    (1 / 2) * n * (2 * s / n + 1 / n) ^ 2 ≤ (2 * s + 1) ^ 2 / (n / 2 + s + 1) ∧
      (2 * s + 1) ^ 2 / (n / 2 + s + 1) ≤ 2 * n * (2 * s / n + 1 / n) ^ 2 := by
  have hn' : 0 < n := by linarith
  have hd : 0 < n / 2 + s + 1 := by linarith
  have h : n * (2 * s / n + 1 / n) ^ 2 = (2 * s + 1) ^ 2 / n := by
    field_simp
  rw [mul_assoc, mul_assoc, h]
  constructor
  · calc
      _ = (2 * s + 1) ^ 2 / (2 * n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith)
  · rw [div_le_iff₀ hd]
    calc
      (2 * s + 1) ^ 2 = (2 * s + 1) ^ 2 / n * n := by field_simp
      _ ≤ (2 * s + 1) ^ 2 / n * (2 * (n / 2 + s + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- The factorization of the Gibbs exponential following (D.11). -/
theorem spin_boltzmann_factorization (β : ℝ) {n : ℝ} (hn : 0 < n) (s : ℝ) :
    Real.exp ((β / n) * s * (s + 1)) =
      Real.exp (n * (β / 4) * (2 * s / n) ^ 2) * Real.exp ((β / 2) * (2 * s / n)) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.BirthDeathRates -/
section
/- Released under Apache 2.0 license as described in the file LICENSE. -/
/-!
# The spin-chain rates in Proposition 3.10

The second index of a transition matrix is its source. The first two cases in the printed
formula instead put the source first. We test that mismatch at two qubits and prove detailed
balance of the transposed off-diagonal formulas with the explicit spin Gibbs weights.
Identification of these rates with the Davies restriction requires the separate twirl calculation.
-/

namespace Papers.arxiv_2607_21798

section

/-- The spin grid, indexed downwards by `k = n/2 − s`. -/
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)

/-- Twice the spin at grid position `k`. Its parity agrees with the number of qubits. -/
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)

/-- The spin label and grid position reconstruct the system size without rounding. -/
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega

/-- Metropolis acceptance for a proposed change in energy. -/
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))

/-- The proposal coefficient for moving one spin upwards, written with `n=2k+j`, `j=2s`. -/
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2

/-- The proposal coefficient for a valid downward step, in the same coordinates. -/
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2

/-- Unnormalized Gibbs weight of a spin sector for the working Hamiltonian. -/
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))

/-- Transposed off-diagonal rules of Proposition 3.10, with source `u` and destination `v`.
The two tests enforce valid boundary steps on both the integer and half-integer grids. -/
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))

/-- Recomputed diagonal of the corrected column generator. -/
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0

/-- At each spin the exit rate is the sum of the rates to its valid neighbors. -/
theorem spinRate_column_sum (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinRate n β v u = 0 := by
  simp [spinRate, Finset.sum_sub_distrib]

/-- Spin dimensions intertwine the two neighboring proposal coefficients. -/
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring

private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]

private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)

/-- Detailed balance for every pair of spins, including the diagonal and both boundaries. -/
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]

/-- The unnormalized Gibbs vector is stationary for the corrected generator. -/
theorem spinRate_stationary (n : ℕ+) (β : ℝ) (v : SpinLevel n) :
    ∑ u, spinGibbsWeight n β u * spinRate n β v u = 0 := by
  simp_rw [spinRate_detailed_balance n β v]
  rw [← Finset.mul_sum, spinRate_column_sum, mul_zero]

/-- Frequency of an upward move for the working Hamiltonian. The reflected move has its negative. -/
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring

/-- Explicit off-diagonal rate for an upward transition. -/
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]

/-- Explicit off-diagonal rate for a downward transition. -/
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))

/-- Positivity of the mass of every parity-admissible spin. -/
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)

/-- Normalized Gibbs probability of a spin sector. -/
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w

/-- The sector probabilities sum to one for all positive qubit counts. -/
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']

/-- The normalized Gibbs spin distribution is stationary. -/
theorem spinProbability_stationary (n : ℕ+) (β : ℝ) (v : SpinLevel n) :
    ∑ u, spinProbability n β u * spinRate n β v u = 0 := by
  simp only [spinProbability, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, spinRate_stationary, zero_mul]

/-- Each off-diagonal rate is nonnegative. At the bottom spin there is no downward move. -/
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl

/-- Every legal downward edge has rate at least `n exp(−β)/12`. Reversibility therefore
permits the conductance argument preceding Corollary D.3 to use the upper spin's mass. -/
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)

/-- Separating the off-diagonal jumps from their total exit rate recovers the generator. -/
theorem spinRate_eq_jump_sub_exit (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinRate n β v u = spinJumpRate n β v u -
      if v = u then ∑ w, spinJumpRate n β w u else 0 := rfl

/-- The jump rates vanish off the two possible neighbors. -/
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]

/-- Each legal jump rate is bounded by the number of spins. -/
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity

/-- As printed, the off-diagonal formulas put the source in the first index, followed by a
column-sum diagonal. This defines the literal rate table used in the two-qubit test. -/
noncomputable def printedSpinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β u v - if v = u then ∑ w, spinJumpRate n β u w else 0

/-- With two qubits at β=0 the singlet and triplet Gibbs weights are 1 and 3, respectively.
The printed column convention gives a nonzero singlet component on their normalized weights. -/
theorem printed_rates_two_qubit_counterexample :
    spinGibbsWeight 2 0 1 = 1 ∧ spinGibbsWeight 2 0 0 = 3 ∧
      (∑ u : SpinLevel 2, (spinGibbsWeight 2 0 u / 4) * printedSpinRate 2 0 1 u) = 1 := by
  have hsum (f : SpinLevel 2 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  have hne : (0 : SpinLevel 2) ≠ 1 := by
    intro h
    have hh : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hd0 : (spinSectorDimension 0 2 : ℝ) = 3 := by rw [spinSectorDimension_eq]; norm_num
  have hd1 : (spinSectorDimension 1 0 : ℝ) = 1 := by rw [spinSectorDimension_eq]; norm_num
  simp only [hsum, printedSpinRate, if_neg hne.symm, ↓reduceIte]
  norm_num [spinGibbsWeight, spinJumpRate, twiceSectorSpin, spinUpProposal, spinDownProposal,
    spinAcceptance, hd0, hd1]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.CriticalMoment -/
section
/- Released under Apache 2.0 license as described in the file LICENSE. -/


/-! # Growth of the critical spin-sector mass -/

namespace Papers.arxiv_2607_21798

section

/-- The quadratic Taylor lower bound for the exponential compensates for the binomial
ratio throughout the quartic window. Here `t=2s+2`. -/
private theorem critical_ratio_bound {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (htn : t ≤ n)
    (hcut : 2 * t ^ 4 ≤ n ^ 3) :
    (n + 2 + t) * (t - 1) ^ 2 ≤ Real.exp (2 * t / n) * ((n + 2 - t) * (t + 1) ^ 2) := by
  let x := t / n
  have ht₀ : 0 ≤ t := by linarith
  have hx : 0 ≤ x := div_nonneg ht₀ hn.le
  have hx₁ : x ≤ 1 := (div_le_one hn).mpr htn
  have hsq : (t + 1) ^ 2 ≤ 4 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3 * t + 1 by linarith)]
  have hsmall : x ^ 3 * (t + 1) ^ 2 ≤ 2 * t := by
    calc
      _ ≤ x ^ 3 * (4 * t ^ 2) := by gcongr
      _ = (2 * t) * (2 * t ^ 4 / n ^ 3) := by dsimp [x]; ring
      _ ≤ (2 * t) * 1 := by gcongr; exact (div_le_one (by positivity)).mpr hcut
      _ = _ := mul_one _
  have hpoly : (1 + x) * (t - 1) ^ 2 ≤ (1 + 2 * x + 2 * x ^ 2) * (1 - x) * (t + 1) ^ 2 := by
    nlinarith only [hsmall, mul_nonneg hx ht₀]
  have hexp : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * x by positivity)
    linarith only [this]
  have hstep : (1 + x) * (t - 1) ^ 2 ≤ Real.exp (2 * x) * ((1 - x) * (t + 1) ^ 2) := by
    rw [← mul_assoc]
    exact hpoly.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hx₁)) (sq_nonneg _))
  have hnx : n * x = t := by dsimp [x]; field_simp
  have hscale : (n + t) * (t - 1) ^ 2 ≤ Real.exp (2 * x) * ((n - t) * (t + 1) ^ 2) := by
    calc
      _ = n * ((1 + x) * (t - 1) ^ 2) := by
        linear_combination -(t - 1) ^ 2 * hnx
      _ ≤ n * (Real.exp (2 * x) * ((1 - x) * (t + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep hn.le
      _ = _ := by linear_combination -Real.exp (2 * x) * (t + 1) ^ 2 * hnx
  have he : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by positivity)
  have hsmall₂ : (t - 1) ^ 2 ≤ Real.exp (2 * x) * (t + 1) ^ 2 := by
    calc
      _ ≤ (t + 1) ^ 2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) he
  rw [show 2 * t / n = 2 * x by dsimp [x]; ring]
  linarith only [hscale, hsmall₂]

/-- Compare adjacent normalized Gibbs masses using the exact spin-multiplicity ratio.
`N` is the system size and `t` is the doubled spin at the upper end of the edge. -/
theorem spinProbability_step_of_ratio (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1)
    (hratio : let N : ℝ := n
      let t : ℝ := twiceSectorSpin n u + 2
      (N + 2 + t) * (t - 1) ^ 2 ≤ Real.exp (β * t / N) * ((N + 2 - t) * (t + 1) ^ 2)) :
    spinProbability n β u ≤ spinProbability n β v := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hjn := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hA : 0 < (N + 2 - t) * (t + 1) ^ 2 := by
    have : 0 < N + 2 - t := by linarith
    have : 0 < t + 1 := by linarith
    positivity
  have hp' : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hdim : a ≤ b * Real.exp (β * t / N) := by
    apply (le_of_mul_le_mul_right _ hA)
    rw [hp', mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by dsimp [b]; positivity)
  have hboltz := workingEnergy_spin_step n j
  let w := Real.exp (-β * workingEnergy n ((j : ℝ) / 2))
  have hE : Real.exp (β * t / N) * w = Real.exp (-β * workingEnergy n (((j : ℝ) + 2) / 2)) := by
    dsimp [w, t, N]
    rw [← Real.exp_add]
    congr 1
    linear_combination β * hboltz
  have hweight : spinGibbsWeight n β u ≤ spinGibbsWeight n β v := by
    unfold spinGibbsWeight
    rw [hj, hu]
    push_cast
    change a * w ≤ b * Real.exp (-β * workingEnergy n (((j : ℝ) + 2) / 2))
    rw [← hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le
  unfold spinProbability
  apply div_le_div_of_nonneg_right hweight
  exact Finset.sum_nonneg fun i _ => (spinGibbsWeight_pos n β i).le

/-- At criticality a step from doubled spin `j` to `j+2` increases the Gibbs mass whenever
`2(j+2)⁴ ≤ n³`. The ordering here uses the original downward grid index. -/
theorem critical_spinProbability_step (n : ℕ+) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) (hcut : 2 * (twiceSectorSpin n u + 2) ^ 4 ≤ (n : ℕ) ^ 3) :
    spinProbability n 2 u ≤ spinProbability n 2 v := by
  apply spinProbability_step_of_ratio n 2 v u hu
  dsimp only
  have hj := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have htn : twiceSectorSpin n u + 2 ≤ (n : ℕ) := by omega
  apply critical_ratio_bound (by exact_mod_cast n.pos)
    (by linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n u)])
    (by exact_mod_cast htn) (by exact_mod_cast hcut)

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.CriticalMomentPairing -/
section
/- Released under Apache 2.0 license as described in the file LICENSE. -/
/-!
# The critical spin second moment

An injection of the lowest `m` spins into the next `m` spins controls the total mass above
spin `m`. Both integer and half-integer spin grids are covered by indexing down from the
maximal spin. This scalar expectation enters the magnetization variance in Section 3.7.
-/

namespace Papers.arxiv_2607_21798

section

/-- The Gibbs expectation of the quadratic Casimir eigenvalue `s(s+1)` in spin coordinates. -/
noncomputable def spinCasimirMoment (n : ℕ+) (β : ℝ) : ℝ :=
  ∑ u : SpinLevel n, spinProbability n β u *
    ((twiceSectorSpin n u : ℝ) / 2 * ((twiceSectorSpin n u : ℝ) / 2 + 1))

private def raiseBy (n : ℕ+) (u : SpinLevel n) (d : ℕ) : SpinLevel n :=
  ⟨u.val - d, (Nat.sub_le _ _).trans_lt u.isLt⟩

private theorem probability_nonneg (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    0 ≤ spinProbability n β u := by
  rw [spinProbability]
  exact div_nonneg (spinGibbsWeight_pos _ _ _).le
    (Finset.sum_nonneg fun i _ ↦ (spinGibbsWeight_pos n β i).le)

/-- Pair the lowest `m` levels with their `m`-step translates, assuming increasing mass on
that window. The bound on the doubled spin includes the odd-system offset of one half. -/
theorem spinCasimirMoment_ge_of_steps (n : ℕ+) (β : ℝ) (m : ℕ)
    (hm : 2 * m ≤ (n : ℕ) / 2 + 1)
    (step : ∀ v u : SpinLevel n, u.val = v.val + 1 → twiceSectorSpin n u + 2 ≤ 4 * m - 1 →
      spinProbability n β u ≤ spinProbability n β v) :
    (m : ℝ) ^ 2 / 2 ≤ spinCasimirMoment n β := by
  let p := spinProbability n β
  let small (u : SpinLevel n) := (n : ℕ) / 2 < u.val + m
  let low := Finset.univ.filter small
  let high := Finset.univ.filter fun u ↦ ¬ small u
  have hp (u : SpinLevel n) : 0 ≤ p u := probability_nonneg n β u
  have hem (u : SpinLevel n) (hu : u ∈ low) : (n : ℕ) / 2 < u.val + m := by
    exact (Finset.mem_filter.mp hu).2
  have hpair (u : SpinLevel n) (hu : u ∈ low) (d : ℕ) (hd : d ≤ m) :
      p u ≤ p (raiseBy n u d) := by
    have hlow := hem u hu
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      refine (ih (by omega)).trans (step _ _ ?_ ?_)
      · change u.val - d = u.val - (d + 1) + 1
        omega
      · have hsize := twiceSectorSpin_add n (raiseBy n u d)
        change 2 * (u.val - d) + _ = _ at hsize
        omega
  let lift (u : SpinLevel n) := raiseBy n u m
  have hinj : Set.InjOn lift (↑low) := by
    intro u hu v hv heq
    have hlow := hem u hu
    have hlow' := hem v hv
    have he : u.val - m = v.val - m := congrArg Fin.val heq
    apply Fin.ext
    omega
  have hsub : low.image lift ⊆ high := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ¬ (n : ℕ) / 2 < (u.val - m) + m
    have := u.isLt
    omega
  have hmass : ∑ u ∈ low, p u ≤ ∑ u ∈ high, p u := calc
    _ ≤ ∑ u ∈ low, p (lift u) := Finset.sum_le_sum fun u hu ↦ hpair u hu m le_rfl
    _ = ∑ v ∈ low.image lift, p v := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hp u
  have htotal : ∑ u ∈ low, p u + ∑ u ∈ high, p u = 1 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ small p).trans (spinProbability_sum n β)
  have hhalf : (1 / 2 : ℝ) ≤ ∑ u ∈ high, p u := by linarith
  let q (u : SpinLevel n) := (twiceSectorSpin n u : ℝ) / 2
  have hq (u : SpinLevel n) : 0 ≤ q u := by dsimp [q]; positivity
  calc
    (m : ℝ) ^ 2 / 2 = (m : ℝ) ^ 2 * (1 / 2) := by ring
    _ ≤ (m : ℝ) ^ 2 * ∑ u ∈ high, p u := mul_le_mul_of_nonneg_left hhalf (sq_nonneg _)
    _ = ∑ u ∈ high, (m : ℝ) ^ 2 * p u := Finset.mul_sum ..
    _ ≤ ∑ u ∈ high, p u * (q u * (q u + 1)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hhi : ¬ (n : ℕ) / 2 < u.val + m := (Finset.mem_filter.mp hu).2
      have hlabel := twiceSectorSpin_add n u
      have hbound : 2 * m ≤ twiceSectorSpin n u := by omega
      have hb : (2 : ℝ) * m ≤ twiceSectorSpin n u := by exact_mod_cast hbound
      have hms : (m : ℝ) ≤ q u := by dsimp [q]; linarith
      rw [mul_comm ((m : ℝ) ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (hp u)
      nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ m) hms, hq u]
    _ ≤ spinCasimirMoment n β :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high) fun u _ _ ↦
        mul_nonneg (hp u) (mul_nonneg (hq u) (by linarith [hq u]))

/-- Pair the lowest `m` levels with their `m`-step translates. Adjacent spin masses increase
throughout the quartic window by the critical Metropolis weight ratio. -/
theorem spinCasimirMoment_ge_of_window (n : ℕ+) (m : ℕ) (hm : 2 * m ≤ (n : ℕ) / 2)
    (hcut : 2 * (4 * m + 1) ^ 4 ≤ (n : ℕ) ^ 3) :
    (m : ℝ) ^ 2 / 2 ≤ spinCasimirMoment n 2 := by
  apply spinCasimirMoment_ge_of_steps n 2 m (by omega)
  intro v u hu hj
  apply critical_spinProbability_step n v u hu
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : _ ≤ 4 * m + 1) 4)).trans hcut

/-- The fourth power of the critical window width equals `n^3`. -/
private theorem criticalScale_fourth (n : ℕ+) :
    (((n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = ((n : ℕ) : ℝ) ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- For `n≥64`, a window of width `⌊n^(3/4)/8⌋` fits the spin grid and satisfies the
quartic ratio cutoff. The last inequality controls the explicit loss from rounding. -/
theorem critical_window_floor (n : ℕ+) (hn : 64 ≤ (n : ℕ)) :
    let x := ((n : ℕ) : ℝ) ^ (3 / 4 : ℝ)
    let m := ⌊x / 8⌋₊
    2 * m ≤ (n : ℕ) / 2 ∧ 2 * (4 * m + 1) ^ 4 ≤ (n : ℕ) ^ 3 ∧ x / 16 ≤ (m : ℝ) := by
  intro x m
  have hnR : (64 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx4 : x ^ 4 = ((n : ℕ) : ℝ) ^ (3 : ℕ) := criticalScale_fourth n
  have hxlo : 16 ≤ x := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h hx (by decide : (4 : ℕ) ≠ 0)
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hnR 3
    nlinarith only [h₁, h₂, hx4]
  have hxhi : x ≤ (n : ℕ) := calc
    _ ≤ ((n : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = _ := Real.rpow_one _
  have hfl : (m : ℝ) ≤ x / 8 := Nat.floor_le (by linarith)
  have hfr : x / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have h : (4 : ℝ) * m ≤ (n : ℕ) := by linarith
    have hh : 4 * m ≤ (n : ℕ) := by exact_mod_cast h
    omega
  constructor
  · have hq : (4 : ℝ) * m + 1 ≤ 3 / 4 * x := by linarith
    have h4 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * m + 1) hq 4
    have h : (2 : ℝ) * (4 * m + 1) ^ 4 ≤ ((n : ℕ) : ℝ) ^ (3 : ℕ) := by
      nlinarith only [h4, hx4, pow_nonneg hx 4]
    exact_mod_cast h
  · linarith

/-- A quartic-window monotonicity bound at criticality gives an explicit `n^(3/2)` lower
bound for the Casimir moment. The scalar moment is distinct from the operator variance. -/
theorem critical_casimirMoment_lower (n : ℕ+) (hn : 64 ≤ (n : ℕ)) :
    ((n : ℕ) : ℝ) ^ (3 / 2 : ℝ) / 512 ≤ spinCasimirMoment n 2 := by
  let x := ((n : ℕ) : ℝ) ^ (3 / 4 : ℝ)
  let m := ⌊x / 8⌋₊
  obtain ⟨hgrid, hcut, hfloor⟩ := critical_window_floor n hn
  have hmoment := spinCasimirMoment_ge_of_window n m hgrid hcut
  change x / 16 ≤ (m : ℝ) at hfloor
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have heq : ((n : ℕ) : ℝ) ^ (3 / 2 : ℝ) = x ^ 2 := by
    change _ = (((n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [heq]
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ x / 16) hfloor]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.NoncriticalMoment -/
section
/- Released under Apache 2.0 license as described in the file LICENSE. -/
/-!
# Noncritical spin moments for Lemma 3.23

An increasing block of spin probabilities furnishes a lower bound on the mean Casimir.
The spin dimension alone supplies a square-root window at every nonnegative temperature.
When β exceeds two, the additional Gibbs weight creates a window of linear size.
-/

namespace Papers.arxiv_2607_21798

section

/-- Spin masses increase throughout a square-root window at every β≥0. -/
theorem spinProbability_step_sqrt (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) (hs : (twiceSectorSpin n u + 2) ^ 2 ≤ 2 * (n : ℕ) + 3) :
    spinProbability n β u ≤ spinProbability n β v := by
  apply spinProbability_step_of_ratio n β v u hu
  let t : ℝ := twiceSectorSpin n u + 2
  let N : ℝ := n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : 0 < N := by dsimp only [N]; exact_mod_cast n.pos
  have hsize := twiceSectorSpin_add n u
  have hsize' := twiceSectorSpin_add n v
  have htn : twiceSectorSpin n u + 2 ≤ (n : ℕ) := by omega
  have hNr : t ≤ N := by dsimp [t, N]; exact_mod_cast htn
  have hs' : t ^ 2 ≤ 2 * N + 3 := by dsimp [t, N]; exact_mod_cast hs
  have hpoly : (N + 2 + t) * (t - 1) ^ 2 ≤ (N + 2 - t) * (t + 1) ^ 2 := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hs')]
  have hnonneg : 0 ≤ (N + 2 - t) * (t + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  exact hpoly.trans (le_mul_of_one_le_left hnonneg (Real.one_le_exp (by positivity)))

/-- At fixed β>2 the Gibbs weights grow up to a doubled spin proportional to n. -/
theorem spinProbability_step_linear (n : ℕ+) {β : ℝ} (hβ : 2 < β) (v u : SpinLevel n)
    (hu : u.val = v.val + 1)
    (hs : (twiceSectorSpin n u : ℝ) + 2 ≤ (1 - 2 / β) * (n : ℕ)) :
    spinProbability n β u ≤ spinProbability n β v := by
  apply spinProbability_step_of_ratio n β v u hu
  let t : ℝ := twiceSectorSpin n u + 2
  let N : ℝ := n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : 0 < N := by dsimp only [N]; exact_mod_cast n.pos
  have hb : 0 < β := by linarith
  have hcut : β * t ≤ (β - 2) * N := by
    change t ≤ (1 - 2 / β) * N at hs
    calc
      β * t ≤ β * ((1 - 2 / β) * N) := mul_le_mul_of_nonneg_left hs hb.le
      _ = (β - 2) * N := by field_simp
  have hsize := twiceSectorSpin_add n u
  have hsize' := twiceSectorSpin_add n v
  have htn : twiceSectorSpin n u + 2 ≤ (n : ℕ) := by omega
  have hNr : t ≤ N := by dsimp [t, N]; exact_mod_cast htn
  have hq : 2 * t ≤ (β * t / N) * (N + 2 - t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hcut), mul_nonneg hb.le ht]
  have hexp : 1 + β * t / N ≤ Real.exp (β * t / N) := by linarith [Real.add_one_le_exp (β*t/N)]
  have hlin : N + 2 + t ≤ Real.exp (β * t / N) * (N + 2 - t) := by
    have hd : 0 ≤ N + 2 - t := by linarith
    calc
      N + 2 + t ≤ (1 + β * t / N) * (N + 2 - t) := by nlinarith only [hq]
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp hd
  have hp : (t - 1) ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
  change (N + 2 + t) * (t - 1) ^ 2 ≤ _
  calc
    _ ≤ (Real.exp (β * t / N) * (N + 2 - t)) * (t + 1) ^ 2 :=
      mul_le_mul hlin hp (sq_nonneg _) (by linarith)
    _ = _ := mul_assoc ..

/-- A finite-size baseline, including one qubit, for the rounding step in both regimes. -/
theorem spinCasimirMoment_ge_half (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    1 / 2 ≤ spinCasimirMoment n β := by
  by_cases h : (n : ℕ) = 1
  · have h₁ : n = 1 := Subtype.ext h
    subst n
    have hsum (f : SpinLevel 1 → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
    have hp := spinProbability_sum 1 β
    rw [hsum] at hp
    unfold spinCasimirMoment
    rw [hsum, hp]
    have ht : twiceSectorSpin 1 0 = 1 := by
      have h := twiceSectorSpin_add 1 0
      change 2 * 0 + twiceSectorSpin 1 0 = 1 at h
      omega
    norm_num [ht]
  have hn := n.pos
  have hpair := spinCasimirMoment_ge_of_steps n β 1 (by omega) (by
    intro v u hu hj
    apply spinProbability_step_sqrt n hβ v u hu
    have hsize := twiceSectorSpin_add n u
    have hsize' := twiceSectorSpin_add n v
    have ht : twiceSectorSpin n u + 2 ≤ 3 := by omega
    by_cases hn₂ : (n : ℕ) = 2
    · have ht' : twiceSectorSpin n u + 2 ≤ 2 := by omega
      have hh := Nat.pow_le_pow_left ht' 2
      omega
    · have hh := Nat.pow_le_pow_left ht 2
      omega)
  norm_num at hpair ⊢
  exact hpair

private theorem moment_ge_of_scale (n : ℕ+) {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x)
    (hxn : x ≤ (n : ℕ))
    (step : ∀ v u : SpinLevel n, u.val = v.val + 1 → (twiceSectorSpin n u : ℝ) + 2 ≤ x →
      spinProbability n β u ≤ spinProbability n β v) :
    x ^ 2 / 512 ≤ spinCasimirMoment n β := by
  by_cases hlarge : 16 ≤ x
  · let m := ⌊x / 8⌋₊
    have hfl : (m : ℝ) ≤ x / 8 := Nat.floor_le (by linarith)
    have hfr : x / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm : (4 : ℝ) * m ≤ (n : ℕ) := by linarith
    have hmn : 4 * m ≤ (n : ℕ) := by exact_mod_cast hm
    have hmoment := spinCasimirMoment_ge_of_steps n β m (by omega) (by
      intro v u hu hj
      apply step v u hu
      have ht : twiceSectorSpin n u + 2 ≤ 4 * m := by omega
      have hr : (twiceSectorSpin n u : ℝ) + 2 ≤ 4 * m := by exact_mod_cast ht
      linarith)
    have hfloor : x / 16 ≤ (m : ℝ) := by linarith
    nlinarith only [mul_self_le_mul_self (by linarith : 0 ≤ x / 16) hfloor, hmoment]
  · have hs : x ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ hx (le_of_not_ge hlarge) 2
    linarith [spinCasimirMoment_ge_half n hβ]

/-- The linear-in-`n` moment bound of Lemma 3.23 holds for every β≥0 and positive n. -/
theorem spinCasimirMoment_linear_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    (n : ℕ) / 512 ≤ spinCasimirMoment n β := by
  let N : ℝ := n
  have hn : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hx := Real.sqrt_nonneg N
  have heq := Real.sq_sqrt (show 0 ≤ N by linarith)
  have hxn : Real.sqrt N ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hn)
  have h := moment_ge_of_scale n hβ hx hxn (by
    intro v u hu hj
    apply spinProbability_step_sqrt n hβ v u hu
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (twiceSectorSpin n u : ℝ) + 2) hj 2
    have hh : ((twiceSectorSpin n u : ℝ) + 2) ^ 2 ≤ 2 * N + 3 := by linarith
    dsimp only [N] at hh
    exact_mod_cast hh)
  simpa only [heq] using h

/-- The low-temperature quadratic moment estimate in Lemma 3.23, with a universal constant. -/
theorem spinCasimirMoment_quadratic_lower (n : ℕ+) {β : ℝ} (hβ : 2 < β) :
    (1 / 2 - 1 / β) ^ 2 * (n : ℕ) ^ 2 / 128 ≤ spinCasimirMoment n β := by
  let N : ℝ := n
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hb : 0 < β := by linarith
  have ha : 0 ≤ 1 - 2 / β := sub_nonneg.mpr ((div_le_one hb).mpr hβ.le)
  have hx : 0 ≤ (1 - 2 / β) * N := mul_nonneg ha hn
  have hxn : (1 - 2 / β) * N ≤ N :=
    mul_le_of_le_one_left hn (by linarith [div_nonneg two_pos.le hb.le])
  have h := moment_ge_of_scale n hb.le hx hxn
    (fun v u hu hj ↦ spinProbability_step_linear n hβ v u hu hj)
  change _ ≤ spinCasimirMoment n β
  calc
    _ = ((1 - 2 / β) * N) ^ 2 / 512 := by dsimp [N]; ring
    _ ≤ _ := h

end

end Papers.arxiv_2607_21798
end

/-! Mission.CriticalSpin -/
section
/-! Uniform bound on the Casimir expectation at the critical point, including
the system sizes below the quartic-window threshold. -/

open Papers.arxiv_2607_21798

namespace DaviesPort

theorem critical_casimir_all_sizes (n : ℕ+) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 4096 ≤ spinCasimirMoment n 2 := by
  by_cases hn : 64 ≤ (n : ℕ)
  · have h := critical_casimirMoment_lower n hn
    have hpos := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (n : ℕ)) (3 / 2 : ℝ)
    change ((n : ℕ) : ℝ) ^ _ / _ ≤ _
    linarith
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast n.property
    have hn₁ : (n : ℝ) ≤ 64 := by exact_mod_cast (show (n : ℕ) ≤ 64 by omega)
    have hs : Real.sqrt (n : ℝ) ≤ 8 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn₀.ne',
      ← Real.sqrt_eq_rpow]
    have hl := spinCasimirMoment_linear_lower n (β := 2) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hs hn₀.le]

end DaviesPort
end

/-! variance.VarianceFromMultiplicity -/
section
/-! # Assembly from the spin-projector multiplicities

This reduction isolates the outstanding representation-theoretic facts: the
physical projectors on the spin grid sum to the identity, and each has the
binomial multiplicity. Its assumptions are independent of temperature.
-/

namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798

/-- The descending spin grid, in the real-spin convention of the mission. -/
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2

theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith

/-- Reindex a sum over the platform's real spin labels by the paper's
integer-valued grid index. This includes even and odd qubit counts. -/
theorem sum_spins_eq {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℝ → M) :
    ∑ s ∈ spins n, f s = ∑ u : SpinLevel n, f (gridSpin n u) := by
  classical
  rw [spins, Finset.sum_image ?_]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [gridSpin_eq]
  · intro i _ j _ h
    exact_mod_cast (show (i : ℝ) = j by linarith)

theorem gibbsMass_of_spin_multiplicities (n : ℕ+)
    (hcomplete : ∑ u : SpinLevel n, Pi n (gridSpin n u) = 1)
    (hrank : ∀ u : SpinLevel n, (Pi n (gridSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ)) (β : ℝ) :
    ∀ u, (rhoPow β 1 n * Pi n (gridSpin n u)).trace.re = spinProbability n β u := by
  let P := fun u : SpinLevel n ↦ Pi n (gridSpin n u)
  let W := rhoPow β 1 n
  have hsector (u : SpinLevel n) :
      (W * P u).trace.re = spinGibbsWeight n β u / partition β n := by
    change (rhoPow β 1 n * Pi n _).trace.re = _
    rw [gibbsMass_Pi, hrank]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re]
    unfold spinGibbsWeight workingEnergy energy gridSpin
    ring
  have hsum : ∑ u : SpinLevel n, (W * P u).trace.re = 1 := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum]
    change (W * (∑ u : SpinLevel n, Pi n (gridSpin n u))).trace.re = 1
    rw [hcomplete, mul_one, DaviesMissionPort.trace_gibbs]
    rfl
  simp_rw [hsector] at hsum
  rw [← Finset.sum_div] at hsum
  have hden : (∑ u, spinGibbsWeight n β u) = partition β n :=
    (div_eq_one_iff_eq (DaviesMissionPort.partition_pos n β).ne').mp hsum
  intro u
  rw [spinProbability, hden]
  exact hsector u

theorem variance_of_spin_multiplicities (n : ℕ+)
    (hcomplete : ∑ u : SpinLevel n, Pi n (gridSpin n u) = 1)
    (hrank : ∀ u : SpinLevel n, (Pi n (gridSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ)) (β : ℝ) :
    gibbsVar β (Stot n 2) = spinCasimirMoment n β / 3 := by
  let P := fun u : SpinLevel n ↦ Pi n (gridSpin n u)
  let W := rhoPow β 1 n
  have hsector := gibbsMass_of_spin_multiplicities n hcomplete hrank β
  rw [gibbsVar_Stot_z, spinCasimirMoment]
  congr 1
  change (W * S2tot n).trace.re = _
  calc
    _ = ((W * S2tot n) * (∑ u : SpinLevel n, Pi n (gridSpin n u))).trace.re := by
      rw [hcomplete, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_assoc, casimir_mul_Pi, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (gridSpin n u * (gridSpin n u + 1)) * (rhoPow β 1 n * Pi n (gridSpin n u)).trace.re = _
      rw [hsector]
      exact mul_comm _ _

/-- Critical variance with its explicit constant, once the two finite-dimensional
spin decomposition facts are supplied for the given system size. -/
theorem critical_variance_of_spin_multiplicities (n : ℕ+)
    (hcomplete : ∑ u : SpinLevel n, Pi n (gridSpin n u) = 1)
    (hrank : ∀ u : SpinLevel n, (Pi n (gridSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ)) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 12288 ≤ gibbsVar 2 (Stot n 2) := by
  rw [variance_of_spin_multiplicities n hcomplete hrank]
  linarith [critical_casimir_all_sizes n]

/-- The exact quantified conclusion of the open mission's Lemma 3.23 follows
from the same spin decomposition. Its universal constant can be taken as 1/1536. -/
theorem lemma_3_23_of_spin_multiplicities
    (hcomplete : ∀ n : ℕ+, ∑ u : SpinLevel n, Pi n (gridSpin n u) = 1)
    (hrank : ∀ (n : ℕ+) (u : SpinLevel n), (Pi n (gridSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ)) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∀ β : ℝ, 2 < β → c * (1 / 2 - 1 / β) ^ 2 * (n : ℝ) ^ 2 ≤ gibbsVar β (Stot n 2)) ∧
      (∀ β : ℝ, 0 ≤ β → β < 2 → c * n ≤ gibbsVar β (Stot n 2)) := by
  refine ⟨1 / 1536, by norm_num, fun n hn ↦ ?_⟩
  let N : ℕ+ := ⟨n, hn⟩
  have h (β : ℝ) : gibbsVar β (Stot n 2) = spinCasimirMoment N β / 3 :=
    variance_of_spin_multiplicities N (hcomplete N) (hrank N) β
  constructor
  · intro β hβ
    rw [h]
    have hq : (1 / 2 - 1 / β) ^ 2 * (n : ℝ) ^ 2 / 128 ≤ spinCasimirMoment N β :=
      spinCasimirMoment_quadratic_lower N hβ
    linarith only [hq, mul_nonneg (sq_nonneg (1 / 2 - 1 / β)) (sq_nonneg (n : ℝ))]
  · intro β hβ _
    rw [h]
    have hl : (n : ℝ) / 512 ≤ spinCasimirMoment N β := spinCasimirMoment_linear_lower N hβ
    linarith

end DaviesPort
end

/-! spinModel.Coordinates -/
section
/- Released under Apache 2.0 license. -/

/-! Computational-basis entries of the mission's three collective spin operators. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
abbrev BitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

private theorem update_eq_iff {n : ℕ} (i : Fin n) (x y : Fin n → Bool) (b : Bool) :
    Function.update x i b = y ↔ (∀ j ≠ i, x j = y j) ∧ b = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [hj], by simp⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i <;> simp_all

private theorem siteOp_entry {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    siteOp i A x y = ∑ b : Bool, if Function.update x i b = y then A (x i) b else 0 := by
  classical
  simp only [siteOp, Matrix.of_apply, update_eq_iff]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.sum_eq_single (y i)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro b _ hb
      exact if_neg fun hc => hb hc.2
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun b _ => if_neg fun hc => h hc.1

theorem pauliAt_apply {n : ℕ} (a : Fin 3) (i : Fin n) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (pauliAt i a) v).ofLp x =
      ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  classical
  change (∑ y : Fin n → Bool, siteOp i (pauli a) x y * v.ofLp y) = _
  simp_rw [siteOp_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul]

theorem Stot_apply {n : ℕ} (a : Fin 3) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (Stot n a) v).ofLp x =
      ∑ i : Fin n, (1 / 2 : ℂ) * ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  calc
    _ = (1 / 2 : ℂ) * ∑ i : Fin n, (toEuclideanLin (pauliAt i a) v).ofLp x := by
      simp [Stot, map_smul, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    _ = _ := by simp only [Finset.mul_sum, pauliAt_apply]

end DaviesPort.Spin
end

/-! PaperLib.RepresentationTheory.SU2.Sl2StarRep -/
section
/-!
# Hermitian $\mathfrak{sl}_2$ $*$-Representations, Casimir Sectors, and Ladder Isometries

This module develops the general theory of Hermitian $\mathfrak{sl}_2$ $*$-representations on
complex inner product spaces, their quadratic Casimir operator, simultaneous orthogonal sector
decompositions, normalized ladder isometries, and finite-dimensional spectral branching:

1. **Hermitian $\mathfrak{sl}_2$ $*$-representations (`Sl2StarRep.IsSl2StarRep`)**:
   equivalence with `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm` under Hermiticity of `Sz` and adjointness
   of `Sp` and `Sm`, normal- and anti-normal-ordered identities for `Sl2StarRep.casimirOp`,
   symmetry, commutation with all generators, and positive semidefiniteness.
2. **Joint Casimir and magnetic sectors (`Sl2StarRep.sector`, `Sl2StarRep.casimirSector`)**:
   normalized raising/lowering ladder maps `Sl2StarRep.stepRaiseIsometry`,
   `Sl2StarRep.raiseToTopIsometry`, and `Sl2StarRep.ladderIsometry`, together with $M$-independence
   of matrix elements and restricted traces for operators commuting with `Sz, Sp, Sm`.
3. **Finite-dimensional spectral decomposition and rank-nullity branching**:
   vanishing of invalid `(twoS, twoM)` sectors, pairwise orthogonality of sectors, exhaustion of
   `V` and `casimirSector twoS` by valid sectors, multiplicity formula
   `dim (casimirSector twoS) = (twoS + 1) * dim (sector twoS twoS)`, and the highest-weight
   rank-nullity identity `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`.
4. **Spin-$1/2$ Pauli witness (`Sl2StarRep.isSl2StarRep_spinHalf`)**:
   concrete realization on `EuclideanSpace ℂ (Fin 2)` verifying `finrank (sector ... 1 1) = 1`,
   `finrank (sector ... 1 (-1)) = 1`, and `sector ... 0 0 = ⊥`.

## Main declarations

* `Sl2StarRep.IsSl2StarRep`, `Sl2StarRep.casimirOp`: Hermitian $\mathfrak{sl}_2$ $*$-representation
  predicate and quadratic Casimir operator `Sz² + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`.
* `Sl2StarRep.IsSl2StarRep.toIsSl2Triple`, `Sl2StarRep.IsSl2StarRep.ofIsSl2Triple`:
  bridge to Mathlib's `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`.
* `Sl2StarRep.IsSl2StarRep.casimirOp_isSymmetric`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sz`,
  `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sp`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sm`,
  `Sl2StarRep.IsSl2StarRep.inner_casimirOp_nonneg`: symmetry, centrality, and positivity of
  `casimirOp`.
* `Sl2StarRep.casimirEigenvalue`, `Sl2StarRep.szEigenvalue`, `Sl2StarRep.sector`,
  `Sl2StarRep.casimirSector`, `Sl2StarRep.raiseCoeff`: eigenvalues, joint sectors, and ladder
  normalization constants.
* `Sl2StarRep.IsSl2StarRep.stepRaiseIsometry`, `Sl2StarRep.IsSl2StarRep.raiseToTopIsometry`,
  `Sl2StarRep.IsSl2StarRep.ladderIsometry`: unitary ladder equivalences between `(twoS, twoM)`
  sectors.
* `Sl2StarRep.IsSl2StarRep.ladderIsometry_comm_of_comm`,
  `Sl2StarRep.IsSl2StarRep.inner_ladderIsometry_of_comm`,
  `Sl2StarRep.IsSl2StarRep.trace_restrict_sector_eq_of_comm`:
  spin-$0$ Wigner–Eckart commutation and $M$-independence of inner products and sector traces.
* `Sl2StarRep.IsSl2StarRep.orthogonalFamily_sector`,
  `Sl2StarRep.IsSl2StarRep.sector_eq_bot_of_not_valid`,
  `Sl2StarRep.IsSl2StarRep.iSup_sector_eq_top`,
  `Sl2StarRep.IsSl2StarRep.casimirSector_eq_iSup_sector`,
  `Sl2StarRep.IsSl2StarRep.finrank_casimirSector_eq`,
  `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`:
  finite-dimensional spectral decomposition and rank-nullity branching.
* `Sl2StarRep.spinHalfSz`, `Sl2StarRep.spinHalfSp`, `Sl2StarRep.spinHalfSm`,
  `Sl2StarRep.isSl2StarRep_spinHalf`: explicit spin-$1/2$ Pauli realization on
  `EuclideanSpace ℂ (Fin 2)`.
-/

section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section StarRepAndCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Hermitian $\mathfrak{sl}_2$ $*$-representation on a complex inner product space `V`. -/
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm

/-- The quadratic Casimir operator `Sz ^ 2 + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`. -/
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)

/-- Definitional unfolding of `Sl2StarRep.casimirOp`. -/
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.casimirOp`. -/
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]

namespace IsSl2StarRep

variable {Sz Sp Sm : V →ₗ[ℂ] V}

/-- The lowering operator is adjoint to the raising operator: `⟪Sm x, y⟫ = ⟪x, Sp y⟫`. -/
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _

/-- Any `IsSl2StarRep` with `Sz ≠ 0` induces `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`. -/
theorem toIsSl2Triple (h : IsSl2StarRep Sz Sp Sm) (hsz : Sz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Sz) Sp Sm where
  h_ne_zero h0 := hsz <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h0 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left (two_ne_zero' ℂ)
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact h.comm_sp_sm
  lie_h_e_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
    calc (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v)
        = (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • Sp v := by rw [hv]
      _ = (2 • Sp) v := by rw [two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sm v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply]
    calc (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v)
        = (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • (-Sm v) := by rw [hv]
      _ = (-(2 • Sm)) v := by
          rw [LinearMap.neg_apply, two_smul, two_smul, LinearMap.add_apply]
          abel

/-- Conversely, an `IsSl2Triple` for `((2 : ℂ) • Sz, Sp, Sm)` with Hermitian generators
yields an `IsSl2StarRep`. -/
theorem ofIsSl2Triple (ht : IsSl2Triple ((2 : ℂ) • Sz) Sp Sm)
    (hsz : Sz.IsSymmetric) (hadj : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ) :
    IsSl2StarRep Sz Sp Sm where
  sz_isSymmetric := hsz
  sp_adjoint_sm := hadj
  comm_sp_sm := by
    have he := ht.lie_e_f
    rwa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp] at he
  comm_sz_sp := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_e_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul] at hv
    have h2 : (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) = (2 : ℂ) • Sp v := by
      calc (2 : ℂ) • (Sz (Sp v) - Sp (Sz v))
          = (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v) := smul_sub _ _ _
        _ = (2 • Sp) v := hv
        _ = (2 : ℂ) • Sp v := by rw [two_smul, two_smul, LinearMap.add_apply]
    calc (Sz ∘ₗ Sp - Sp ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sp v) - Sp (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sp v) - Sp (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sp v) := by rw [h2]
      _ = Sp v := by rw [smul_smul]; norm_num
  comm_sz_sm := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_f_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply] at hv
    have h2 : (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) = (2 : ℂ) • (-Sm v) := by
      calc (2 : ℂ) • (Sz (Sm v) - Sm (Sz v))
          = (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v) := smul_sub _ _ _
        _ = -(2 • Sm) v := hv
        _ = (2 : ℂ) • (-Sm v) := by
            rw [two_smul, two_smul, LinearMap.add_apply]
            abel
    calc (Sz ∘ₗ Sm - Sm ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sm v) - Sm (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sm v) - Sm (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (-Sm v)) := by rw [h2]
      _ = (-Sm) v := by rw [smul_smul]; norm_num

/-- Normal-ordered Casimir identity: `S² = Sz² + Sz + Sm ∘ₗ Sp`. -/
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module

/-- Anti-normal-ordered Casimir identity: `S² = Sz² - Sz + Sp ∘ₗ Sm`. -/
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module

/-- The Casimir operator of an `IsSl2StarRep` is symmetric (Hermitian). -/
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]

/-- `casimirOp` commutes with `Sz`. -/
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]

/-- `casimirOp` commutes with `Sp`. -/
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module

/-- `casimirOp` commutes with `Sm`. -/
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module

/-- The Casimir operator is positive semidefinite: `0 ≤ Re ⟪x, casimirOp x⟫`. -/
theorem inner_casimirOp_nonneg (h : IsSl2StarRep Sz Sp Sm) (x : V) :
    0 ≤ (⟪x, casimirOp Sz Sp Sm x⟫_ℂ).re := by
  have h1 : ⟪x, Sz (Sz x)⟫_ℂ = ((‖Sz x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sz_isSymmetric x (Sz x), inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, Sp (Sm x)⟫_ℂ = ((‖Sm x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sm_adjoint_sp x (Sm x), inner_self_eq_norm_sq_to_K]; simp
  have h3 : ⟪x, Sm (Sp x)⟫_ℂ = ((‖Sp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sp_adjoint_sm x (Sp x), inner_self_eq_norm_sq_to_K]; simp
  rw [casimirOp_apply, inner_add_right, inner_smul_right, inner_add_right, h1, h2, h3]
  have hcast : (((‖Sz x‖ ^ 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (((‖Sm x‖ ^ 2 : ℝ) : ℂ) + ((‖Sp x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖Sz x‖ ^ 2 + (1 / 2 : ℝ) * (‖Sm x‖ ^ 2 + ‖Sp x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

end IsSl2StarRep

end StarRepAndCasimir

section SectorAndLadder

/-- The quadratic Casimir eigenvalue `(twoS / 2) * (twoS / 2 + 1)` for `twoS = 2s`. -/
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)

/-- Definitional unfolding of `Sl2StarRep.casimirEigenvalue`. -/
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl

/-- `casimirEigenvalue` is injective on `ℕ`. -/
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))

/-- The spin-projection eigenvalue `m = twoM / 2` for `twoM = 2m`. -/
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2

/-- Definitional unfolding of `Sl2StarRep.szEigenvalue`. -/
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl

/-- `szEigenvalue` is injective on `ℤ`. -/
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast

/-- The joint `(twoS, twoM)` eigenspace of `casimirOp Sz Sp Sm` and `Sz`. -/
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)

/-- Definitional unfolding of `Sl2StarRep.sector`. -/
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl

/-- Membership characterization for `Sl2StarRep.sector`. -/
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

/-- The total-spin Casimir eigenspace for `twoS = 2s`. -/
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)

/-- Definitional unfolding of `Sl2StarRep.casimirSector`. -/
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl

/-- Membership characterization for `Sl2StarRep.casimirSector`. -/
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]

/-- Squared ladder normalization `(s - m)(s + m + 1) = (2s - 2m)(2s + 2m + 2) / 4`. -/
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4

/-- Definitional unfolding of `Sl2StarRep.raiseCoeff`. -/
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl

/-- Positivity of `raiseCoeff` for `-(twoS : ℤ) ≤ twoM < twoS`. -/
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity

namespace IsSl2StarRep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}

private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

/-- `Sp` maps `sector twoS twoM` into `sector twoS (twoM + 2)`. -/
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- `Sm` maps `sector twoS twoM` into `sector twoS (twoM - 2)`. -/
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- Action of `Sm ∘ Sp` on `sector twoS twoM`. -/
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module

/-- Action of `Sp ∘ Sm` on `sector twoS twoM`. -/
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module

/-- Squared norm identity `‖Sp v‖² = raiseCoeff twoS twoM * ‖v‖²` on `sector twoS twoM`. -/
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp

/-- Highest-weight characterization: `v ∈ sector twoS twoS ↔ Sp v = 0 ∧ (2 • Sz) v = twoS • v`. -/
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module

/-- Single-step normalized raising isometry `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS (twoM + 2)`. -/
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }

/-- Evaluation of `stepRaiseIsometry` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl

/-- Evaluation of `stepRaiseIsometry.symm` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl

private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _

private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl

private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))

/-- Canonical normalized iterated raising isometry from `sector twoS twoM` to `sector twoS twoS`. -/
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)

/-- Canonical ladder linear isometry equivalence `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS twoM'`. -/
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm

/-- `ladderIsometry` from `twoM` to itself is the identity map. -/
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]

private theorem raiseToTopIsometry_step (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (p : ℤ)
    (hlo : -(d : ℤ) ≤ p) (hhi : p + 2 ≤ d) (hp : Even ((d : ℤ) - p))
    (hp' : Even ((d : ℤ) - (p + 2))) (w : sector Sz Sp Sm d p) :
    h.raiseToTopIsometry d p hlo (by omega) hp w =
      h.raiseToTopIsometry d (p + 2) (by omega) hhi hp'
        (h.stepRaiseIsometry d p hlo (by omega) w) := by
  let k := ((d : ℤ) - (p + 2)).toNat / 2
  have hk : ((d : ℤ) - p).toNat / 2 = k + 1 := by dsimp [k]; omega
  apply Subtype.ext
  simp only [raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
  change (iterateRaiseIsometry h d p (((d : ℤ) - p).toNat / 2) _ _ w : V) =
    (iterateRaiseIsometry h d (p + 2) k _ _ (h.stepRaiseIsometry d p _ _ w) : V)
  have htransport {k₁ k₂ : ℕ} (hk' : k₁ = k₂)
      (hb : p + 2 * (k₁ : ℤ) ≤ d) :
      (iterateRaiseIsometry h d p k₁ hlo hb w : V) =
        (iterateRaiseIsometry h d p k₂ hlo (by omega) w : V) := by
    subst k₂
    rfl
  rw [htransport hk]
  simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]

/-- Lowering a normalized ladder vector one weight step from the top-sector identification.
The input can have the top weight, and the output can have the bottom weight. -/
theorem coe_ladderIsometry_top_sub_two_apply (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (m : ℤ)
    (hlo : -(d : ℤ) < m) (hhi : m ≤ d) (hpar : Even ((d : ℤ) - m))
    (v : sector Sz Sp Sm d d) :
    (h.ladderIsometry d d (m - 2) (by omega) le_rfl (by simp)
      (by obtain ⟨r, hr⟩ := hpar; omega) (by omega)
      (by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩) v : V) =
      (((Real.sqrt (raiseCoeff d (m - 2)))⁻¹ : ℝ) : ℂ) •
        Sm (h.ladderIsometry d d m (by omega) le_rfl (by simp) hlo.le hhi hpar v : V) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, m = p + 2 := ⟨m - 2, by omega⟩
  have hl : -(d : ℤ) ≤ p := by obtain ⟨r, hr⟩ := hpar; omega
  have hp : Even ((d : ℤ) - p) := by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩
  let x := h.ladderIsometry d d p (by omega) le_rfl (by simp) hl (by omega) hp v
  let y := h.ladderIsometry d d (p + 2) (by omega) le_rfl (by simp) hlo.le hhi hpar v
  have hstep : h.stepRaiseIsometry d p hl (by omega) x = y := by
    apply (h.raiseToTopIsometry d (p + 2) hlo.le hhi hpar).injective
    rw [← h.raiseToTopIsometry_step d p hl hhi hp hpar x]
    simp [x, y, ladderIsometry]
  have hx : x = (h.stepRaiseIsometry d p hl (by omega)).symm y := by
    rw [← hstep, LinearIsometryEquiv.symm_apply_apply]
  have hcast (q : ℤ) (hq : q = p) (hlq : -(d : ℤ) ≤ q) (hhq : q ≤ d)
      (hpq : Even ((d : ℤ) - q)) :
      (h.ladderIsometry d d q (by omega) le_rfl (by simp) hlq hhq hpq v : V) = (x : V) := by
    subst q
    rfl
  rw [hcast (p + 2 - 2) (by omega), hx, coe_stepRaiseIsometry_symm_apply, add_sub_cancel_right]

section InvariantOperator

variable {E : V →ₗ[ℂ] V}

/-- An operator commuting with `Sz, Sp, Sm` commutes with `casimirOp Sz Sp Sm`. -/
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']

/-- An operator commuting with `Sz, Sp, Sm` preserves every `(twoS, twoM)` sector. -/
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩

private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.1
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep

/-- **Spin-$0$ Wigner–Eckart commutation**: `ladderIsometry` commutes with any invariant `E`. -/
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ =
      Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩) : V)
  exact congrArg Subtype.val h_symm

/-- **$M$-independence of matrix elements** for spin-$0$ invariant operators. -/
theorem inner_ladderIsometry_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (x y : sector Sz Sp Sm twoS twoM) :
    ⟪(h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : V),
        E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : V)⟫_ℂ =
      ⟪(x : V), E (y : V)⟫_ℂ := by
  let Φ := h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  rw [h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' y]
  exact Φ.inner_map_map x ⟨E y.1, mem_sector_map_of_comm hEz hEp hEm y.2⟩

/-- **$M$-independence of sector traces** for spin-$0$ invariant operators. -/
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']

end InvariantOperator

section FiniteDimensionalSpectrum

private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl

/-- Distinct `(twoS, twoM)` sectors are pairwise orthogonal. -/
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩

variable [FiniteDimensional ℂ V]

/-- Invalid `(twoS, twoM)` pairs give `sector = ⊥`. -/
theorem sector_eq_bot_of_not_valid (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ}
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    sector Sz Sp Sm twoS twoM = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  obtain ⟨twoS', twoM', hlo', hhi', hpar', hc', hμ'⟩ :=
    exists_twoS_twoM_of_hasJointEigenvector h hv0 hcas hsz
  obtain rfl := casimirEigenvalue_inj hc'
  obtain rfl := szEigenvalue_inj hμ'
  exact hbad ⟨hlo', hhi', hpar'⟩

/-- Simultaneous spectral decomposition: the `(twoS, twoM)` sectors span all of `V`. -/
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)

/-- Every `casimirSector twoS` decomposes orthogonally over its `twoS + 1` magnetic sectors. -/
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

/-- Dimension of `casimirSector twoS`: `(twoS + 1)` times the highest-weight multiplicity. -/
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]

/-- Rank-nullity branching identity for any finite-dimensional `IsSl2StarRep`. -/
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega

end FiniteDimensionalSpectrum

end IsSl2StarRep

end SectorAndLadder

section SpinHalfWitness

/-- Spin-`z` Pauli generator `(1 / 2) σ_z` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfSz`. -/
theorem spinHalfSz_def :
    (spinHalfSz : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSz`. -/
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Raising Pauli generator `σ_+` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSp`. -/
theorem spinHalfSp_def :
    (spinHalfSp : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSp`. -/
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl

/-- Lowering Pauli generator `σ_-` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSm`. -/
theorem spinHalfSm_def :
    (spinHalfSm : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSm`. -/
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl

/-- Non-vacuity witness: the spin-`1/2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` satisfy
`Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_spinHalf : IsSl2StarRep spinHalfSz spinHalfSp spinHalfSm where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, spinHalfSz_apply, Fin.isValue, one_div, neg_mul,
      RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, map_mul, map_inv₀, one_ne_zero, map_neg,
      mul_neg, ite_mul, map_ofNat]
    ring
  sp_adjoint_sm x y := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  comm_sp_sm := by
    ext v i
    fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  comm_sz_sp := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring
  comm_sz_sm := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring

/-- The spin-`1/2` generator `spinHalfSz` is nonzero. -/
theorem spinHalfSz_ne_zero : spinHalfSz ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [EuclideanSpace.basisFun_apply] at h00

/-- The Casimir operator of the spin-`1/2` Pauli representation equals `(3 / 4) • id`. -/
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 1` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 1) = 1 := by
  have hmem : ∀ v : EuclideanSpace ℂ (Fin 2),
      v ∈ sector spinHalfSz spinHalfSp spinHalfSm 1 1 ↔ v 1 = 0 := fun v ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      isSl2StarRep_spinHalf.mem_sector_top_iff_sp_eq_zero, PiLp.ext_iff, PiLp.ext_iff]
    simp only [Fin.forall_fin_two, spinHalfSp_apply, PiLp.smul_apply,
      spinHalfSz_apply, smul_eq_mul, Fin.isValue]
    constructor
    · rintro ⟨⟨h0, _⟩, _⟩; simpa using h0
    · intro h1; simp [h1]
  let e : sector spinHalfSz spinHalfSp spinHalfSm 1 1 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨WithLp.toLp 2 ![c, 0], (hmem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ by
        fin_cases i <;> simp [(hmem v.1).mp v.2]
      right_inv := fun c ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 (-1)` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_neg_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 (-1)) = 1 := by
  have heq := (isSl2StarRep_spinHalf.stepRaiseIsometry 1 (-1) (by omega) (by omega)).toLinearEquiv
  rw [heq.finrank_eq]
  exact finrank_sector_spinHalf_one_one

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 0 0` is trivial (`⊥`). -/
theorem sector_spinHalf_zero_zero :
    sector spinHalfSz spinHalfSp spinHalfSm 0 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcas := (mem_sector_iff.mp hv).1
  rw [casimirOp_spinHalf, LinearMap.smul_apply, LinearMap.id_apply, casimirEigenvalue_def] at hcas
  norm_num at hcas
  exact hcas

end SpinHalfWitness

end Sl2StarRep
end
end

/-! PaperLib.RepresentationTheory.SU2.SpinBallot -/
section
/- Numerical spin multiplicities from the Apache-2.0 PaperLib SatoTate module. -/
section
namespace TauCeti.SU2
/-- **Ballot multiplicity** `b(n, k)`, equal to `1` for `k = 0` and `C(n, k) - C(n, k - 1)` for
`k ≥ 1`. For `2k ≤ n`, `b(n, k)` is the multiplicity of the irreducible representation
`Sym^{n - 2k}(ℂ²)` in `(ℂ²)^{⊗ n}` and counts lattice paths of length `n` with `k` down-steps
satisfying the ballot condition. -/
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)

/-- Definitional unfolding of `TauCeti.SU2.ballotMultiplicity`. -/
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)

/-- At `k = 0`, the ballot multiplicity `b(n, 0)` equals `1`. -/
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)

/-- At positive index `k + 1`, the ballot multiplicity is `C(n, k + 1) - C(n, k)`. -/
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]

/-- For `n ≥ 1`, `b(n, n) = 0` (unless `n = 1` where `C(1, 1) - C(1, 0) = 0` as well). -/
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega

/-- Above `n`, the ballot multiplicity vanishes (`b(n, k) = 0` for `n < k`). -/
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]

/-- **Strict unimodality of binomial coefficients below the median:** for `1 ≤ k` and `2k ≤ n`,
`C(n, k - 1) < C(n, k)`. -/
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Positivity of ballot multiplicities in the Schur–Weyl range `2k ≤ n`:** `0 < b(n, k)`. -/
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)


end TauCeti.SU2
end
end

/-! PaperLib.RepresentationTheory.SU2.TensorBranching -/
section
/- Spin staircase and multiplicities from the Apache-2.0 PaperLib TensorBranching module. -/
section
open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section SpinHalfTensor

/-- Collective spin-projection weight `∑ i, (± 1/2)` of a spin-`1/2` configuration `σ`. -/
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Definitional unfolding of `Sl2StarRep.spinHalfSzWeight`. -/
theorem spinHalfSzWeight_def (n : ℕ) :
    spinHalfSzWeight n = fun σ ↦ ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.spinHalfSzWeight`. -/
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card

private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring

/-- Collective spin-`z` operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSz`. -/
theorem spinHalfTensorSz_def (n : ℕ) :
    (spinHalfTensorSz n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSz`. -/
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Collective raising operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSp`. -/
theorem spinHalfTensorSp_def (n : ℕ) :
    (spinHalfTensorSp n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSp`. -/
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Collective lowering operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSm`. -/
theorem spinHalfTensorSm_def (n : ℕ) :
    (spinHalfTensorSm n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSm`. -/
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]

private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring

/-- The $n$-site spin-$1/2$ operators form a Hermitian $\mathfrak{sl}_2$ $*$-representation. -/
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]

/-- Weight-space dimension of `(2 • spinHalfTensorSz n)` at `twoM : ℤ`. -/
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩

/-- Highest-weight dimension in the `n`-site spin-`1/2` system equals the ballot multiplicity. -/
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega


end SpinHalfTensor
open TauCeti.SU2
/-- Positivity and binomial-difference formula for `ballotMultiplicity n ((n - twoS) / 2)`. -/
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega


end Sl2StarRep
end
end

/-! spinModel.TensorSpectrum -/
section
/- Released under Apache 2.0 license. The sector transport and dimension proofs
are adapted from the Formal Papers TensorSpectrum module. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798

/-- Read each coordinate of a spin string as its computational basis bit. -/
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)

/-- The bit at a single coordinate uses the standard two-state equivalence. -/
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl

/-- Isometric identification of the bitstring and spin-string computational bases. -/
noncomputable def spinBasis (n : ℕ) :
    BitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)

/-- The change of coordinates only relabels amplitudes. -/
theorem spinBasis_apply {n : ℕ} (v : BitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl

private theorem update_bit {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2) :
    spinBits (Function.update σ i c) = Function.update (spinBits σ) i (finTwoEquiv c) := by
  funext j
  by_cases h : j = i <;> simp [spinBits, h]

private theorem cartesian_z {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, Stot_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hu : Function.update (spinBits σ) i false = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
  · have hu : Function.update (spinBits σ) i true = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]

private theorem cartesian_raise {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v +
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

private theorem cartesian_lower {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v -
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

/-- Conjugate a computational-basis matrix into the standard collective-spin realization. -/
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)

/-- Conjugation acts on the relabeled wavefunction by the original matrix. -/
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : BitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)

private theorem cartesian_casimir (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    S2tot n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  simp only [S2tot, ← pow_two]
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]

/-- The physical complex raising combination becomes the canonical tensor ladder operator. -/
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (Stot n 0 + Complex.I • Stot n 1) = spinHalfTensorSp n := by
  apply inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (cartesian_raise (n := n))

/-- The squared total-spin matrix is the canonical SU(2) Casimir on the tensor product. -/
theorem inSpinBasis_S2tot (n : ℕ) :
    inSpinBasis n (S2tot n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (Stot n 2) = spinHalfTensorSz n := inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (Stot n 0 - Complex.I • Stot n 1) =
      spinHalfTensorSm n := by
    apply inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (cartesian_lower (n := n))
  rw [cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm

/-- The spin-`j/2` sector of the physical matrices, with energy before normalizing by `n`. -/
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (BitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (S2tot n)) (casimirEigenvalue j)

/-- Relabeling the computational basis identifies the actual Pauli eigenspace with the
standard highest-weight construction. -/
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_S2tot, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_S2tot]
    exact mem_casimirSector_iff.mp hw

/-- The physical spin multiplicity includes all valid and invalid doubled-spin labels. -/
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]

/-- In the integer coordinates `n = 2k + j`, the actual eigenspace has the dimension used
in the Gibbs distribution of Appendix D. -/
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp

/-- The spin sectors exhaust the Hilbert space of the physical system. -/
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

end DaviesPort.Spin
end

/-! spinModel.ProjectorTrace -/
section
/- Released under Apache 2.0 license. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis

/-- Counting diagonal entries in the mission spectral projection gives the
dimension of the eigenspace, including the case of an absent eigenvalue. -/
theorem trace_specProj {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (h : H.IsHermitian) (r : ℝ) :
    (specProj h r).trace = (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) : ℂ) := by
  classical
  have hcard : (Finset.univ.filter (fun i : d => h.eigenvalues i = r)).card =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace]
    apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (h.eigenvalues i = r) ↔ ((h.eigenvalues i : ℂ) = (r : ℂ))
    exact Complex.ofReal_inj.symm
  rw [← hcard, specProj, Matrix.trace_mul_cycle]
  change ((star h.eigenvectorUnitary : Matrix d d ℂ) * (h.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal _).trace = _
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Finset.sum_boole]

end DaviesPort.Spin
end

/-! spinModel.Complete -/
section
/- Released under Apache 2.0 license. -/

namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798

private noncomputable def grid (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2

private theorem grid_cast (n : ℕ+) (u : SpinLevel n) :
    ((grid n u * (grid n u + 1) : ℝ) : ℂ) = casimirEigenvalue (twiceSectorSpin n u) := by
  simp [grid, casimirEigenvalue_def]

theorem trace_Pi_grid (n : ℕ+) (u : SpinLevel n) :
    (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [Pi, trace_specProj]
  change (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (S2tot n))
    ((grid n u * (grid n u + 1) : ℝ) : ℂ)) : ℂ) = _
  rw [grid_cast]
  change (Module.finrank ℂ (physicalSpinSector n (twiceSectorSpin n u)) : ℂ) = _
  exact_mod_cast ((congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _))

private theorem grid_inj (n : ℕ+) :
    Function.Injective (fun u : SpinLevel n => grid n u * (grid n u + 1)) := by
  intro u v h
  have he := congrArg Complex.ofReal h
  rw [grid_cast, grid_cast] at he
  have hj := casimirEigenvalue_inj he
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  exact Fin.ext (by omega)

private theorem eigenvalues_in_grid (n : ℕ+) (i : Fin (n : ℕ) → Bool) :
    ∃ u : SpinLevel n, (S2tot_isHermitian n).eigenvalues i = grid n u * (grid n u + 1) := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let r := h.eigenvalues i
  let T := toEuclideanLin (S2tot n)
  let v := h.eigenvectorBasis i
  have heig : v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    simpa [T, v, r, Matrix.toLpLin_apply, Complex.coe_smul] using congrFun (h.mulVec_eigenvectorBasis i) x
  by_contra hno
  have hperp : v ∈ (⨆ j, physicalSpinSector n j)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j w hw
    by_cases hvalid : j ≤ (n : ℕ) ∧ Even ((n : ℕ) - j)
    · have hdiff : casimirEigenvalue j ≠ (r : ℂ) := by
        intro hsame
        obtain ⟨hle, k, hk⟩ := hvalid
        let u : SpinLevel n := ⟨k, by omega⟩
        have hj : twiceSectorSpin n u = j := by
          have hu := twiceSectorSpin_add n u
          change 2 * k + _ = _ at hu
          omega
        apply hno
        refine ⟨u, Complex.ofReal_injective ?_⟩
        rw [grid_cast, hj]
        exact hsame.symm
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).orthogonalFamily_eigenspaces hdiff ⟨w, hw⟩ ⟨v, heig⟩
    · have hz : Module.finrank ℂ (physicalSpinSector n j) = 0 := by
        rw [finrank_physicalSpinSector, if_neg hvalid, mul_zero]
      have : w = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hw
      simp [this]
  rw [iSup_physicalSpinSector, Submodule.top_orthogonal_eq_bot] at hperp
  exact (h.eigenvectorBasis.toBasis.ne_zero i) (by simpa [v] using hperp)

theorem sum_Pi_grid (n : ℕ+) :
    (∑ u : SpinLevel n, Pi n ((twiceSectorSpin n u : ℝ) / 2)) = 1 := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let U : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ := h.eigenvectorUnitary
  change ∑ u : SpinLevel n, (U * Matrix.diagonal (fun i =>
    if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0) * Uᴴ) = 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag (i : Fin (n : ℕ) → Bool) :
      (∑ u : SpinLevel n, (if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0)) = 1 := by
    obtain ⟨v,hv⟩ := eigenvalues_in_grid n i
    change h.eigenvalues i = _ at hv
    simp [hv, (grid_inj n).eq_iff]
  have hfun : (∑ u : SpinLevel n, (fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
      then (1 : ℂ) else 0)) = (fun _ => (1 : ℂ)) := by funext i; simpa using hdiag i
  have hsum := map_sum (Matrix.diagonalAddMonoidHom (Fin (n : ℕ) → Bool) ℂ)
    (fun u : SpinLevel n => fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
        then (1 : ℂ) else 0) Finset.univ
  change Matrix.diagonal _ = ∑ u : SpinLevel n, Matrix.diagonal _ at hsum
  rw [← hsum, hfun, Matrix.diagonal_one, mul_one]
  exact h.eigenvectorUnitary.property.2

end DaviesPort.Spin
end

/-! variance.PhysicalBounds -/
section
/-! # Thermal variance of the physical total spin -/

namespace DaviesPort
open DaviesMFHeis MFHeisGibbs Papers.arxiv_2607_21798

theorem gibbsVar_eq_spinCasimirMoment (n : ℕ+) (β : ℝ) :
    gibbsVar β (Stot n 2) = spinCasimirMoment n β / 3 :=
  variance_of_spin_multiplicities n (Spin.sum_Pi_grid n) (Spin.trace_Pi_grid n) β

theorem critical_variance (n : ℕ+) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 12288 ≤ gibbsVar 2 (Stot n 2) :=
  critical_variance_of_spin_multiplicities n (Spin.sum_Pi_grid n) (Spin.trace_Pi_grid n)

/-- Lemma 3.23 on the mission's Gibbs state, with the uniform choice 1/1536. -/
theorem lemma_3_23 :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∀ β : ℝ, 2 < β → c * (1 / 2 - 1 / β) ^ 2 * (n : ℝ) ^ 2 ≤ gibbsVar β (Stot n 2)) ∧
      (∀ β : ℝ, 0 ≤ β → β < 2 → c * n ≤ gibbsVar β (Stot n 2)) :=
  lemma_3_23_of_spin_multiplicities Spin.sum_Pi_grid Spin.trace_Pi_grid

end DaviesPort
end

/-! variational.PhysicalUpperBounds -/
section
/-! # Physical spectral-gap upper bounds in all three regimes -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis

/-- Theorem 3.21, including its uniform dependence on inverse temperature. -/
theorem theorem_3_21 :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≠ 2 →
      gap (Lloc β n) ≤
          ((dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) : ℝ) : EReal) ∧
      (β < 2 → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤ c) ∧
      (2 < β → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤
        (n : ℝ)⁻¹ * (c * β ^ 2 / (β - 2) ^ 2)) :=
  upper_bounds_of_variance DaviesPort.lemma_3_23

/-- At critical inverse temperature the full physical spectral gap is at most
`3072 / √n`, including every positive finite system size. -/
theorem critical_physical_gap (n : ℕ) (hn : 1 ≤ n) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) :=
  critical_gap_of_gibbsVar hn (DaviesPort.critical_variance ⟨n, hn⟩)

end DaviesMissionPort
end


open DaviesMFHeis

/-- Critical magnetization trial bound for every positive system size. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) :=
  DaviesMissionPort.critical_physical_gap n hn

