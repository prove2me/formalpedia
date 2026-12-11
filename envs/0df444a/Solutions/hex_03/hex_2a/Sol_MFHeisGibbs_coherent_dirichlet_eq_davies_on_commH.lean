-- Prove2me | solution 1 for MFHeisGibbs.coherent_dirichlet_eq_davies_on_commH
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T05:08:40.224239+00:00
-- url     : https://prove2.me/submissions/41f3c235-1576-4465-8843-3fc3e6d3e979

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
import Theorems.hex_90.hex_43.Thm_DaviesMFHeis_corollary_C_4

/-! Adapted from the accepted Proposition 1 proof (Formal Papers, PaperLib and Tau Ceti,
Apache 2.0). -/

noncomputable section
namespace CDAux
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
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
section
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
end HeisenbergPort
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem herm_mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem herm_cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
end
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, herm_mul_cfc hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, herm_cfc_mul hA, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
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
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith
omit [DecidableEq d] in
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
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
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
private theorem trace_comm_aux (H R X Y : Matrix d d ℂ) (hH : H.IsHermitian)
    (hc : R * H = H * R) :
    (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace := by
  have h1 : (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * R * (H * Y)).trace := by
    calc (R * (Xᴴ * H) * R * Y).trace = (R * Xᴴ * (H * R) * Y).trace := by simp only [mul_assoc]
      _ = (R * Xᴴ * (R * H) * Y).trace := by rw [hc]
      _ = _ := by simp only [mul_assoc]
  have h2 : (R * (H * Xᴴ) * R * Y).trace = (R * Xᴴ * R * (Y * H)).trace := by
    calc (R * (H * Xᴴ) * R * Y).trace = ((R * H) * (Xᴴ * R * Y)).trace := by simp only [mul_assoc]
      _ = ((H * R) * (Xᴴ * R * Y)).trace := by rw [hc]
      _ = (R * (Xᴴ * R * Y) * H).trace := by rw [mul_assoc, Matrix.trace_mul_comm H]
      _ = _ := by simp only [mul_assoc]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, h1, h2]
private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  have hc : Commute (thermalWeight H (β / 2)) H := by
    unfold thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  rw [trace_comm_aux H _ X Y hH hc.eq]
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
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
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent ..
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]
private theorem zero_sector_orthogonal {n : ℕ} (β : ℝ) {w : ℝ} (hw : w ≠ 0)
    {X Y : Op n} (hx : X ∈ commH n) (hy : AtFrequency w Y) : kmsInner β X Y = 0 := by
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  rw [kmsInner_eq_gibbsKMS]
  exact gibbsKMS_orthogonal_of_commutator _ (Hn_isHermitian n) _ hw.symm _ _ hz hy
theorem offdiagonal_gain_loss {n : ℕ} {w v : ℝ} (β : ℝ) {A B X : Op n}
    (ha : Hn n * A - A * Hn n = w • A)
    (hb : Hn n * B - B * Hn n = v • B)
    (hx : X ∈ commH n) (hne : w ≠ v) :
    kmsInner β X (Aᴴ * X * B) = 0 ∧
    kmsInner β X (Aᴴ * B * X) = 0 ∧ kmsInner β X (X * (Aᴴ * B)) = 0 := by
  have hA := AtFrequency.adj (show AtFrequency w A from ha)
  have hB : AtFrequency v B := hb
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  refine ⟨zero_sector_orthogonal β (show -w + 0 + v ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hz).mul hB), ?_, ?_⟩
  · exact zero_sector_orthogonal β (show -w + v + 0 ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hB).mul hz)
  · exact zero_sector_orthogonal β (show 0 + (-w + v) ≠ 0 by intro e; apply hne; linarith) hx (hz.mul (hA.mul hB))
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexConjugate
namespace PhaseDiagram
private noncomputable def test {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]
private noncomputable def pairTerm {n : ℕ} (β : ℝ) (X A B : Op n) : ℂ :=
  test β X (Aᴴ * X * B) - (1/2 : ℂ) * (test β X (Aᴴ * B * X) + test β X (X * (Aᴴ * B)))
private theorem pair_diag {n : ℕ} (h : ℝ → ℂ) (β : ℝ) (X : Op n) (hx : X ∈ commH n)
    (i : Fin n) (a : Fin 3) :
    pairTerm β X (sigFilter h i a) (sigFilter h i a) =
      ∑ w ∈ bohr n, ((‖h w‖ ^ 2 : ℝ) : ℂ) * pairTerm β X (sig i a w) (sig i a w) := by
  classical
  let S := bohr n
  let F (w : ℝ) := sig i a w
  change pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) = _
  have expand :
      pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) =
      ∑ w ∈ S, ∑ v ∈ S, (conj (h w) * h v) * pairTerm β X (F w) (F v) := by
    simp only [pairTerm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    simp only [← Complex.star_def]
    ring
  rw [expand]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_eq_single w]
  · congr 1
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  · intro v hv hne
    obtain ⟨hg,hl,hr⟩ := offdiagonal_gain_loss β (pauli_frequency i a w) (pauli_frequency i a v) hx hne.symm
    change _ * (kmsInner β X _ - _ * (kmsInner β X _ + kmsInner β X _)) = _
    simp only [F] at *
    rw [hg, hl, hr]
    ring
  · exact fun hn => (hn hw).elim
private noncomputable def transitionTest {n : ℕ} (β : ℝ) (X : Op n) :
    Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun T := test β X (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  map_add' T U := by
    rw [← map_add]
    congr 1
    simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    rw [← map_smul]
    congr 1
    simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      RingHom.id_apply, smul_comm c]
private theorem transition_single {n : ℕ} (β : ℝ) (X A : Op n) :
    transitionTest β X (sandwich A) = pairTerm β X A A := by
  change test β X (_ - _ • (_ + _)) = _
  simp [sandwich, conjMap, pairTerm, mul_assoc, mul_add]
theorem coherent_eq_davies_commuting {n : ℕ} (β : ℝ) (f : ℝ → ℂ)
    (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LC β f n) X = dirichlet β (LD β f n) X := by
  let h (w : ℝ) := f (β*w)
  have equal : transitionTest β X (transC h n) =
      transitionTest β X (transD (fun w => ‖h w‖^2) n) := by
    simp only [transC, transD, map_sum, map_smul, smul_eq_mul, transition_single,
      pair_diag h β X hx]
  change ((test β X) (-((LC β f n) X))).re = ((test β X) (-((LD β f n) X))).re
  rw [map_neg, map_neg]
  exact congrArg (fun z : ℂ => (-z).re) equal
end PhaseDiagram
end
end CDAux

open MFHeisGibbs

theorem solution {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LC β f n) X = dirichlet β (LD β f n) X :=
  CDAux.PhaseDiagram.coherent_eq_davies_commuting β f X hx
