-- Prove2me | solution 1 for MFHeisGibbs.remark_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:11:34.064267+00:00
-- url     : https://prove2.me/submissions/ee224d7b-e3db-4e26-b6d3-8c61e64d8cfc

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
noncomputable section
set_option maxHeartbeats 2400000
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]
theorem lindbladLinear_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich A) = dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, mul_assoc]
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
theorem fTilde_norm_reflect {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖fTilde f x‖ = ‖fTilde f (-x)‖ := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  conv_lhs => rw [hf.2 x]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))
theorem metropolis_KMS : IsKMSFilter fM := by
  have cont : Continuous fM := by
    apply continuous_if_le continuous_id continuous_const continuousOn_const
    · fun_prop
    · intro x hx
      change x = 0 at hx
      simp [hx]
  refine ⟨⟨cont, ?_⟩, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [fM, if_pos hx.le, fM, if_neg (by linarith : ¬ -x ≤ 0)]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show -x / 2 + - -x / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    · simp [fM]
    · simp only [fM, if_neg hx.not_ge, if_pos (neg_nonpos.mpr hx.le), map_one, mul_one]
  · intro x
    by_cases h : x ≤ 0
    · simp [fM,h]
    · rw [fM, if_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
  · have h : ((fun x => ‖fM x‖ ^ 2) '' Iic 0) = ({1} : Set ℝ) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [fM, show x ≤ 0 from hx]
      · rintro (rfl : r = 1)
        exact ⟨0, show (0 : ℝ) ≤ 0 by rfl, by simp [fM]⟩
    simp [cStar, h]
theorem fTilde_rate (f : ℝ → ℂ) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (-β*w/2) = ‖f (β*w)‖ ^ 2 := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  rw [mul_right_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  rw [show β*w/4 + β*w/4 + -β*w/2 = 0 by ring, Real.exp_zero, one_mul]
theorem fTilde_rate_reverse {f : ℝ → ℂ} (hf : KMSRel f) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (β*w/2) = ‖f (β*(-w))‖ ^ 2 := by
  rw [fTilde_norm_reflect hf (β*w), ← mul_neg]
  simpa only [mul_neg, neg_mul, neg_neg] using fTilde_rate f β (-w)
end MFHeisGibbs
end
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
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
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
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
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
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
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
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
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
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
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
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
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
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]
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
end PhaseDiagram
end
section
section
namespace PhaseDiagram.Weighted
open Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev phase_WeightedDivergence_Mat (d : Type*) := Matrix d d ℂ
private def phase_WeightedDivergence_sandwichTrace (R X Y : phase_WeightedDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem phase_WeightedDivergence_sandwichTrace_sub_left (R X Y Z : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R (X - Y) Z = phase_WeightedDivergence_sandwichTrace R X Z - phase_WeightedDivergence_sandwichTrace R Y Z := by
  simp only [phase_WeightedDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem phase_WeightedDivergence_sandwichTrace_left (R B X Y : phase_WeightedDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    phase_WeightedDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem phase_WeightedDivergence_sandwichTrace_right (R B X Y : phase_WeightedDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    phase_WeightedDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]
private def phase_WeightedDivergence_forwardTerm (B Y : phase_WeightedDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def phase_WeightedDivergence_reverseTerm (B Y : phase_WeightedDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
private theorem phase_WeightedDivergence_trace_adjoint_pair (R B X Y : phase_WeightedDivergence_Mat d) {β ω : ℝ} (w evenW : ℝ → ℝ)
    (hf : evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenW ω : ℂ) * phase_WeightedDivergence_sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) +
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm B Y) := by
  rw [phase_WeightedDivergence_sandwichTrace_sub_left, phase_WeightedDivergence_sandwichTrace_left _ _ _ _ _ hl,
    phase_WeightedDivergence_sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hf, hb]
  unfold phase_WeightedDivergence_forwardTerm phase_WeightedDivergence_reverseTerm phase_WeightedDivergence_sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl
private theorem phase_WeightedDivergence_trace_forward_add_reverse (R B X Y : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) + phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm Bᴴ Y) =
      -2 * phase_WeightedDivergence_sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : phase_WeightedDivergence_forwardTerm B Y + phase_WeightedDivergence_reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [phase_WeightedDivergence_forwardTerm, phase_WeightedDivergence_reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold phase_WeightedDivergence_sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
variable {ι a : Type*} [Fintype ι] [Fintype a]
private theorem phase_WeightedDivergence_sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) (w : ℝ → ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]
private theorem phase_WeightedDivergence_weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenW ω : ℂ) *
      phase_WeightedDivergence_sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * phase_WeightedDivergence_sandwichTrace R X (∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [phase_WeightedDivergence_trace_adjoint_pair R _ X Y w evenW (hf _) (hb _) (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [phase_WeightedDivergence_sum_reversed_terms E B q hq R X Y w, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, phase_WeightedDivergence_trace_forward_add_reverse]
  simp only [phase_WeightedDivergence_sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring
variable [DecidableEq d]
theorem gibbsKMS_weighted_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω)) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-(∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k - (1 / 2 : ℂ) •
          ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k))))) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (evenW ω : ℂ) *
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
  have h := phase_WeightedDivergence_weighted_commutator_sum E B q hq R X Y w evenW hf hb hl hr
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenW ω : ℂ) * (phase_WeightedDivergence_sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold phase_WeightedDivergence_sandwichTrace
  ring
end PhaseDiagram.Weighted
end
end
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
open scoped Matrix
namespace PhaseDiagram
private theorem ld_as_davies (f : ℝ → ℂ) (β : ℝ) (n : ℕ) :
    LD β f n = DaviesMFHeis.daviesGen (Hn_isHermitian n) (fun w => ‖f (β*w)‖^2)
      (fun k : Fin n × Fin 3 => pauliAt k.1 k.2) := by
  change lindbladLinear n _ = _
  simp only [transD, map_sum, map_smul, lindbladLinear_sandwich, DaviesMFHeis.daviesGen, Fintype.sum_prod_type,
    bohr, sig, Finset.smul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private theorem ld_action (f : ℝ → ℂ) (β : ℝ) (n : ℕ) (Y : Op n) :
    LD β f n Y = ∑ w ∈ bohr n, (‖f (β*w)‖ ^ 2 : ℝ) •
      ∑ k : Fin n × Fin 3, let B := sig k.1 k.2 w
        Bᴴ * Y * B - (1/2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B)) := by
  rw [ld_as_davies]
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.dissipator, LinearMap.sum_apply, bohr,
    mul_assoc, sig]
  simp only [← Complex.ofReal_pow, Complex.coe_smul]
theorem filter_bilinear (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-LD β f n Y) = (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ((‖fTilde f (β*w)‖^2 : ℝ) : ℂ) * kmsInner β
        (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
        (sig k.1 k.2 w * Y - Y * sig k.1 k.2 w) := by
  classical
  let hH := Hn_isHermitian n
  let J (k : Fin n × Fin 3) := pauliAt k.1 k.2
  have hJ (k : Fin n × Fin 3) : J ((Equiv.refl _) k) = (J k)ᴴ :=
    (pauliAt_isHermitian k.1 k.2).eq.symm
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  have freqs : sectorFrequencies (fun μ : energyLevels (Hn n) hH => (μ : ℝ)) = bohr n := by
    rw [levels, bohr, HeisenbergPort.bohrFrequencies_subtype]
    rfl
  rw [ld_action, ← freqs]
  simp only [sig, mission_bohr_component, kmsInner_eq_gibbsKMS]
  exact Weighted.gibbsKMS_weighted_divergence (Hn n) hH J (Equiv.refl _) hJ
    (fun w => ‖f (β*w)‖^2) (fun w => ‖fTilde f (β*w)‖^2)
    (fTilde_rate f β) (fTilde_rate_reverse hf β) X Y
theorem filter_energy (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X : Op n) :
    dirichlet β (LD β f n) X = (1/2 : ℝ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ‖fTilde f (β*w)‖^2 * kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w) := by
  have h := congrArg Complex.re (filter_bilinear f hf β n X X)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [dirichlet, kmsNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using h
theorem filter_dirichlet_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ)
    (n : ℕ) (X : Op n) :
    cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
      dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X := by
  let N (w : ℝ) (k : Fin n × Fin 3) :=
    kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
  have hN (w k) : 0 ≤ N w k := (missionKMSCore n β).re_inner_nonneg _
  have rate (w : ℝ) :
      cStar f * ‖fTilde fM (β*w)‖^2 ≤ ‖fTilde f (β*w)‖^2 ∧
      ‖fTilde f (β*w)‖^2 ≤ ‖fTilde fM (β*w)‖^2 := by
    obtain ⟨hl, hu⟩ := rate_comparison hf (β*w)
    simp only [fTilde, norm_mul, mul_pow]
    rw [mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩
  rw [LDM, filter_energy fM metropolis_KMS.1, filter_energy f hf.1, mul_left_comm (cStar f)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp_rw [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).1 (hN w k)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).2 (hN w k)
end PhaseDiagram
end
section
namespace MFHeisGibbs
end MFHeisGibbs
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
theorem IsDaviesGap.eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g : ℝ} (h : IsDaviesGap L g) :
    0 < g ∧ Module.End.HasEigenvalue (-L) (g : ℂ) := h.1
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
end HeisenbergPort
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
end QuantumInformation
end
end
section
section
namespace QuantumInformation
open Matrix
@[simp] private theorem pauliMulPhase_false_false_left (x z : Bool) :
    pauliMulPhase false false x z = 0 := by cases x <;> cases z <;> rfl
@[simp] private theorem pauliMulPhase_zx : pauliMulPhase false true true false = 1 := rfl
@[simp]
lemma pauliNUnitary_zero_false_false {n : ℕ} :
    pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 :=
  Subtype.ext pauliNMat_zero_false_false
lemma pauliNUnitary_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNMat_mul k₁ k₂ x₁ z₁ x₂ z₂)
lemma pauliNUnitary_inv {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z)⁻¹ = pauliNUnitary (-k) x z := by
  apply inv_eq_of_mul_eq_one_left
  rw [pauliNUnitary_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, neg_add_cancel, add_zero, Bool.xor_self,
    pauliNUnitary_zero_false_false]
noncomputable def pauliQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := Set.range
    (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦ pauliNUnitary p.1 p.2.1 p.2.2)
  mul_mem' := by
    rintro _ _ ⟨⟨k₁, x₁, z₁⟩, rfl⟩ ⟨⟨k₂, x₂, z₂⟩, rfl⟩
    exact ⟨(k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i),
      fun i ↦ xor (x₁ i) (x₂ i), fun i ↦ xor (z₁ i) (z₂ i)),
      (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
  one_mem' := ⟨⟨0, fun _ ↦ false, fun _ ↦ false⟩, pauliNUnitary_zero_false_false⟩
  inv_mem' := by
    rintro _ ⟨⟨k, x, z⟩, rfl⟩
    exact ⟨⟨-k, x, z⟩, (pauliNUnitary_inv k x z).symm⟩
lemma pauliNUnitary_mem_pauliQubitGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNUnitary k x z ∈ pauliQubitGroup n :=
  ⟨⟨k, x, z⟩, rfl⟩
@[simp, grind =]
theorem mem_pauliQubitGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ pauliQubitGroup n ↔ ∃ k : ZMod 4, ∃ x z : Fin n → Bool, U = pauliNUnitary k x z :=
  ⟨fun ⟨⟨k, x, z⟩, h⟩ ↦ ⟨k, x, z, h.symm⟩, fun ⟨k, x, z, h⟩ ↦ ⟨⟨k, x, z⟩, h.symm⟩⟩
lemma pauliSiteX_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteX i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
lemma pauliSiteY_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteY i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
lemma pauliSiteZ_mem_pauliQubitGroup {n : ℕ} (i : Fin n) : pauliSiteZ i ∈ pauliQubitGroup n :=
  pauliNUnitary_mem_pauliQubitGroup _ _ _
theorem pauliQubitGroup_eq_closure_sites {n : ℕ} (hn : 0 < n) :
    pauliQubitGroup n = Subgroup.closure
      ((Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
        Set.range (pauliSiteZ (n := n))) := by
  classical
  let S : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    (Set.range (pauliSiteX (n := n)) ∪ Set.range (pauliSiteY (n := n))) ∪
      Set.range (pauliSiteZ (n := n))
  change pauliQubitGroup n = Subgroup.closure S
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · let i₀ : Fin n := ⟨0, hn⟩
    have hI_eq : pauliSiteZ i₀ * pauliSiteX i₀ * pauliSiteY i₀ =
        pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false) := by
      simp only [pauliSiteZ_def, pauliSiteX_def, pauliSiteY_def, pauliNUnitary_mul]
      have h1 : ∀ j : Fin n, pauliMulPhase false (Function.update (fun _ ↦ false) i₀ true j)
          (Function.update (fun _ ↦ false) i₀ true j) false =
          if j = i₀ then (1 : ZMod 4) else 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      have h2 : ∀ j : Fin n,
          pauliMulPhase (false ^^ Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j ^^ false)
            (Function.update (fun _ ↦ false) i₀ true j)
            (Function.update (fun _ ↦ false) i₀ true j) = 0 := by
        intro j; by_cases hj : j = i₀ <;> simp [hj]
      simp_rw [h1, h2, Finset.sum_ite_eq', Finset.sum_const_zero, zero_add, add_zero]
      rw [show (if i₀ ∈ Finset.univ then (1 : ZMod 4) else 0) = 1 from by simp]
      congr 1 <;> funext j <;> by_cases hj : j = i₀ <;> simp [hj]
    let pI := pauliNUnitary (n := n) 1 (fun _ ↦ false) (fun _ ↦ false)
    have hpI : pI ∈ Subgroup.closure S := by
      dsimp only [pI]
      rw [← hI_eq]
      exact (Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem
        (Subgroup.subset_closure (Or.inr ⟨i₀, rfl⟩))
        (Subgroup.subset_closure (Or.inl (Or.inl ⟨i₀, rfl⟩))))
        (Subgroup.subset_closure (Or.inl (Or.inr ⟨i₀, rfl⟩)))
    have hphase : ∀ m : ZMod 4,
        pauliNUnitary (n := n) m (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S := by
      intro m
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 :=
        match m with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))
      rcases hm with rfl | rfl | rfl | rfl
      · simpa only [pauliNUnitary_zero_false_false] using (Subgroup.closure S).one_mem
      · exact hpI
      · have h2 : pI * pI = pauliNUnitary (n := n) 2 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_mul]
          simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero,
            Bool.false_xor]
          rfl
        rw [← h2]; exact (Subgroup.closure S).mul_mem hpI hpI
      · have h3 : pI⁻¹ = pauliNUnitary (n := n) 3 (fun _ ↦ false) (fun _ ↦ false) := by
          dsimp only [pI]
          rw [pauliNUnitary_inv]
          rfl
        rw [← h3]; exact (Subgroup.closure S).inv_mem hpI
    have hsingle : ∀ (i : Fin n) (xb zb : Bool),
        pauliNUnitary (n := n) 0 (if xb then Function.update (fun _ ↦ false) i true
          else fun _ ↦ false)
          (if zb then Function.update (fun _ ↦ false) i true else fun _ ↦ false) ∈
          Subgroup.closure S := by
      intro i xb zb
      cases xb <;> cases zb
      · change pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) ∈ Subgroup.closure S
        rw [pauliNUnitary_zero_false_false]
        exact (Subgroup.closure S).one_mem
      · exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    have hsupp : ∀ (s : Finset (Fin n)) (x z : Fin n → Bool),
        (∀ j ∉ s, x j = false ∧ z j = false) →
        ∃ k : ZMod 4, pauliNUnitary k x z ∈ Subgroup.closure S := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x z hs
        have hx : x = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).1
        have hz : z = fun _ ↦ false := funext fun j ↦ (hs j (Finset.notMem_empty j)).2
        subst hx hz
        exact ⟨0, hphase 0⟩
      | insert i s his ih =>
        intro x z hs
        let x' := Function.update x i false
        let z' := Function.update z i false
        obtain ⟨k₀, hk₀⟩ := ih x' z' fun j hj ↦ by
          by_cases hji : j = i
          · simp [x', z', hji]
          · simp only [x', z', Function.update_of_ne hji]
            exact hs j fun hmem ↦ hj ((Finset.mem_insert.mp hmem).resolve_left hji)
        let sx := if x i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        let sz := if z i then Function.update (fun _ : Fin n ↦ false) i true else fun _ ↦ false
        refine ⟨k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j), ?_⟩
        have hmul : pauliNUnitary k₀ x' z' * pauliNUnitary 0 sx sz = pauliNUnitary
            (k₀ + 0 + ∑ j : Fin n, pauliMulPhase (x' j) (z' j) (sx j) (sz j)) x z := by
          rw [pauliNUnitary_mul]
          congr 1 <;> funext j <;> by_cases hji : j = i
          · subst hji; cases hx : x j <;> simp [x', sx, hx]
          · cases hx : x i <;> simp [x', sx, hji, hx]
          · subst hji; cases hz : z j <;> simp [z', sz, hz]
          · cases hz : z i <;> simp [z', sz, hji, hz]
        rw [← hmul]
        exact (Subgroup.closure S).mul_mem hk₀ (hsingle i (x i) (z i))
    intro U hU
    obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hU
    obtain ⟨m, hm⟩ := hsupp Finset.univ x z fun j hj ↦ absurd (Finset.mem_univ j) hj
    have hmul : pauliNUnitary (n := n) (k - m) (fun _ ↦ false) (fun _ ↦ false) *
        pauliNUnitary m x z = pauliNUnitary k x z := by
      rw [pauliNUnitary_mul]
      simp_rw [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor,
        sub_add_cancel]
    rw [← hmul]
    exact (Subgroup.closure S).mul_mem (hphase (k - m)) hm
  · rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact pauliSiteX_mem_pauliQubitGroup i
    · exact pauliSiteY_mem_pauliQubitGroup i
    · exact pauliSiteZ_mem_pauliQubitGroup i
end QuantumInformation
end
end
section
section
noncomputable section
open scoped ComplexOrder Kronecker Matrix
namespace QuantumInformation
section PauliStrings
@[simp]
theorem trace_pauliBitMat (x z : Bool) :
    (pauliBitMat x z).trace = if x = false ∧ z = false then 2 else 0 := by
  cases x <;> cases z <;> simp [Matrix.trace, Fin.sum_univ_two]
end PauliStrings
end QuantumInformation
end
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section NormalizedHSInner
variable {ι : Type*} [Fintype ι]
noncomputable def normalizedHSInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace
theorem normalizedHSInner_def (A B : Matrix ι ι ℂ) :
    normalizedHSInner A B = (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace := by
  rfl
@[simp, grind =]
theorem normalizedHSInner_zero_right (A : Matrix ι ι ℂ) :
    normalizedHSInner A 0 = 0 := by
  simp [normalizedHSInner_def]
theorem normalizedHSInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    normalizedHSInner A (B₁ + B₂) = normalizedHSInner A B₁ + normalizedHSInner A B₂ := by
  simp [normalizedHSInner_def, mul_add]
@[simp, grind =]
theorem normalizedHSInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner A (c • B) = c * normalizedHSInner A B := by
  simp only [normalizedHSInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring
theorem normalizedHSInner_sum_right {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → Matrix ι ι ℂ) :
    normalizedHSInner A (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedHSInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, normalizedHSInner_add_right, ih]
theorem normalizedHSInner_eq_div_two_pow {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normalizedHSInner A B = ((2 ^ n : ℂ)⁻¹) * (Aᴴ * B).trace := by
  rw [normalizedHSInner_def]
  congr 2
  simp [Fintype.card_pi]
end NormalizedHSInner
section PauliTraceOrthonormality
lemma trace_pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 ^ n : ℂ) else 0 := by
  have htrace :
      (pauliNMat k x z).trace =
        pauliPhase k * ∏ i : Fin n, (pauliBitMat (x i) (z i)).trace := by
    simp only [Matrix.trace, Matrix.diag, pauliNMat_def]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
      pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Fintype.sum_equiv finTwoEquiv.symm
      (fun b ↦ pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b))
      (fun b' ↦ pauliBitMat (x i) (z i) b' b') (fun _ ↦ rfl)
  rw [htrace]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hex : ∃ i : Fin n, ¬ (x i = false ∧ z i = false) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin n, (pauliBitMat (x j) (z j)).trace) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [trace_pauliBitMat]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hi
    rw [hprod, mul_zero]
private lemma xor_fun_eq_false_iff {n : ℕ} (u v : Fin n → Bool) :
    (fun i ↦ xor (u i) (v i)) = (fun _ ↦ false) ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; exact Bool.xor_self _⟩
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp_all
lemma trace_pauliNMat_conjTranspose_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    ((pauliNMat 0 x₁ z₁)ᴴ * pauliNMat 0 x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliNMat_conjTranspose, neg_zero, pauliNMat_mul, trace_pauliNMat]
  simp only [xor_fun_eq_false_iff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hz : ∀ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₁ i) (z₁ i) = 0 := fun i ↦
      pauliMulPhase_self _ _
    simp_rw [hz, Finset.sum_const_zero, add_zero, pauliPhase_zero, one_mul]
  · rfl
@[simp]
theorem normalizedHSInner_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    normalizedHSInner (pauliNMat 0 x₁ z₁) (pauliNMat 0 x₂ z₂) =
      if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [normalizedHSInner_eq_div_two_pow, trace_pauliNMat_conjTranspose_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · exact mul_zero _
end PauliTraceOrthonormality
section PauliExpansion
noncomputable def pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) : ℂ :=
  normalizedHSInner (pauliNMat 0 x z) A
theorem pauliNCoeff_def {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff A x z = normalizedHSInner (pauliNMat 0 x z) A := by
  rfl
@[simp, grind =]
lemma pauliNCoeff_zero {n : ℕ} (x z : Fin n → Bool) :
    pauliNCoeff (n := n) 0 x z = 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_zero_right]
@[simp, grind =]
lemma pauliNCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (c • A) x z = c * pauliNCoeff A x z := by
  rw [pauliNCoeff_def, normalizedHSInner_smul_right, pauliNCoeff_def]
lemma pauliNCoeff_sum {n : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x z : Fin n → Bool) :
    pauliNCoeff (∑ i ∈ s, f i) x z = ∑ i ∈ s, pauliNCoeff (f i) x z := by
  rw [pauliNCoeff_def, normalizedHSInner_sum_right]
  rfl
@[simp, grind =]
lemma pauliNCoeff_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNCoeff (pauliNMat 0 x₁ z₁) x₂ z₂ = if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_pauliNMat]
  by_cases h : x₁ = x₂ ∧ z₁ = z₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (x₂ = x₁ ∧ z₂ = z₁) := fun ⟨hx, hz⟩ ↦ h ⟨hx.symm, hz.symm⟩
    simp [h, h']
private lemma sum_pauliNCoeff_smul_pauliNMat {n : ℕ}
    (c : (Fin n → Bool) × (Fin n → Bool) → ℂ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (∑ q : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) = c p := by
  have hcongr :
      (∑ q : (Fin n → Bool) × (Fin n → Bool),
        pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) =
        ∑ q : (Fin n → Bool) × (Fin n → Bool), if q = p then c q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliNCoeff_smul, pauliNCoeff_pauliNMat]
    simp only [← Prod.ext_iff]
    split_ifs <;> simp
  rw [hcongr]
  simp
theorem linearIndependent_pauliNMat (n : ℕ) :
    LinearIndependent ℂ
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ pauliNMat 0 p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hcoeff := congrArg (fun M ↦ pauliNCoeff M q.1 q.2) hg
  rw [pauliNCoeff_sum, pauliNCoeff_zero, sum_pauliNCoeff_smul_pauliNMat] at hcoeff
  exact hcoeff
private lemma card_pauliIndex_eq_finrank (n : ℕ) :
    Fintype.card ((Fin n → Bool) × (Fin n → Bool)) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
noncomputable def pauliNBasis (n : ℕ) :
    Module.Basis ((Fin n → Bool) × (Fin n → Bool)) ℂ
      (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)
@[simp, grind =]
theorem pauliNBasis_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    pauliNBasis n p = pauliNMat 0 p.1 p.2 := by
  change (basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)) p = pauliNMat 0 p.1 p.2
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
@[simp, grind =]
theorem pauliNBasis_repr_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliNBasis n).repr A p = pauliNCoeff A p.1 p.2 := by
  have hrepr := congrArg (fun M ↦ pauliNCoeff M p.1 p.2) ((pauliNBasis n).sum_repr A)
  rw [pauliNCoeff_sum] at hrepr
  simp_rw [pauliNBasis_apply] at hrepr
  rw [sum_pauliNCoeff_smul_pauliNMat] at hrepr
  exact hrepr
theorem eq_sum_pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ p : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff A p.1 p.2 • pauliNMat 0 p.1 p.2 := by
  simpa only [pauliNBasis_repr_apply, pauliNBasis_apply] using ((pauliNBasis n).sum_repr A).symm
end PauliExpansion
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation
theorem localSpin_commutant (n : ℕ+) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (h : ∀ a i, Commute (siteSpin a i) X) : ∃ z : ℂ, X = z • 1 := by
  classical
  have hsite (a : Fin 3) (i : Fin (n : ℕ)) : Commute (sitePauli a i) X := by
    have hh := (h a i).smul_left (2 : ℂ)
    have he : (2 : ℂ) • siteSpin a i = sitePauli a i := by
      rw [siteSpin, smul_smul]
      norm_num
    rwa [he] at hh
  have hgroup (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ pauliQubitGroup n) :
      Commute U.val X := by
    rw [pauliQubitGroup_eq_closure_sites n.pos] at hU
    refine Subgroup.closure_induction (p := fun g _ ↦ Commute g.val X) ?_ ?_ ?_ ?_ hU
    · rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hsite 0 i
      · exact hsite 1 i
      · exact hsite 2 i
    · exact Commute.one_left _
    · intro g g' _ _ hg hg'
      exact hg.mul_left hg'
    · intro g _ hg
      exact Commute.units_inv_left (u := Unitary.toUnits g) hg
  have hmat (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Commute A X := by
    rw [eq_sum_pauliNCoeff A]
    apply Commute.sum_left
    intro p _
    apply Commute.smul_left
    exact hgroup (pauliNUnitary 0 p.1 p.2) (mem_pauliQubitGroup_iff.mpr ⟨_, _, _, rfl⟩)
  obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j ↦ hmat _)
  exact ⟨z, hz.symm.trans (Algebra.algebraMap_eq_smul_one z)⟩
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs Matrix DaviesMissionPort Papers.arxiv_2607_21798
private theorem ld_one (f : ℝ → ℂ) (β : ℝ) (n : ℕ) : LD β f n 1 = 0 := by
  simp [LD, lindbladOf, ← two_smul ℂ, smul_smul]
theorem filtered_scalar_kernel {f : ℝ → ℂ} (hf : IsKMSFilter f) (β : ℝ) (n : ℕ)
    (hn : 1 ≤ n) : ScalarKernel (LD β f n) := by
  intro X
  constructor
  · intro hx
    let B (w : ℝ) (k : Fin n × Fin 3) := sig k.1 k.2 w
    let C (w : ℝ) (k : Fin n × Fin 3) := B w k * X - X * B w k
    let W (w : ℝ) (k : Fin n × Fin 3) := ‖fTilde f (β*w)‖^2 * kmsNormSq β (C w k)
    have hw (w k) : 0 ≤ W w k :=
      mul_nonneg (sq_nonneg _) ((missionKMSCore n β).re_inner_nonneg _)
    have h := filter_energy f hf.1 β n X
    have zero : dirichlet β (LD β f n) X = 0 := by simp [dirichlet, hx, kmsInner]
    rw [zero] at h
    have hsum : ∑ w ∈ bohr n, ∑ k, W w k = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    have hc (w : ℝ) (hw' : w ∈ bohr n) (k : Fin n × Fin 3) : Commute (B w k) X := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => Finset.sum_nonneg fun k _ => hw w k)).mp hsum w hw'
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw w k)).mp hz k (Finset.mem_univ _)
      have hweight : 0 < ‖fTilde f (β*w)‖^2 := by
        have hrate := ((mul_pos hf.2.2 (show 0 < ‖fM (β*w)‖^2 by
          unfold fM; split_ifs <;> simp [Real.exp_ne_zero])).trans_le (rate_comparison hf (β*w)).1)
        have hmul := fTilde_rate f β w
        by_contra! hn
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos (-β*w/2)).le]
      have hzero := (mul_eq_zero.mp hterm).resolve_left hweight.ne'
      change (kmsInner β (C w k) (C w k)).re = 0 at hzero
      rw [kmsInner_eq_gibbsKMS] at hzero
      exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff (Hn_isHermitian n) β _).mp hzero)
    apply localSpin_commutant (⟨n, hn⟩ : ℕ+) X
    intro a i
    rw [siteSpin, ← HeisenbergPort.pauliAt_eq_sitePauli]
    apply Commute.smul_left
    change Commute (@pauliAt n i a) X
    rw [← sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)]
    apply Commute.sum_left
    intro w hw'
    rw [← mission_bohr_component]
    apply hc w _ (i,a)
    have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
      apply Finset.coe_injective
      rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
      simp [specFinset]
    change w ∈ sectorFrequencies (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ)) at hw'
    have freqEq : sectorFrequencies (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ)) = bohr n := by
      rw [lev, bohr, HeisenbergPort.bohrFrequencies_subtype]
      rfl
    exact freqEq ▸ hw'
  · rintro ⟨c, rfl⟩
    rw [map_smul, ld_one, smul_zero]
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
private theorem kms_conj {n : ℕ} (β : ℝ) (X Y : Op n) :
    (starRingEnd ℂ) (kmsInner β X Y) = kmsInner β Y X := by
  simpa only [kmsInner_eq_gibbsKMS] using gibbsKMS_conj (Hn n) β X Y
theorem filter_symmetric_positive {n : ℕ} (β : ℝ) {f : ℝ → ℂ} (hf : KMSRel f) :
    (∀ X Y : Op n, kmsInner β (-LD β f n X) Y = kmsInner β X (-LD β f n Y)) ∧
    (∀ X : Op n, 0 ≤ dirichlet β (LD β f n) X) := by
  constructor
  · intro X Y
    have h := congrArg (starRingEnd ℂ) (filter_bilinear f hf β n Y X)
    rw [filter_bilinear f hf β n X Y]
    simpa only [map_div₀, map_one, map_ofNat, map_mul, map_sum, Complex.conj_ofReal, kms_conj] using h
  · intro X
    rw [filter_energy f hf]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg
      fun k _ => mul_nonneg (sq_nonneg _) ((missionKMSCore n β).re_inner_nonneg _))
private theorem specGap_of_attained {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n)) {g : ℝ}
    (hs : ∀ X Y, kmsInner β (-L X) Y = kmsInner β X (-L Y))
    (hp : ∀ X, 0 ≤ dirichlet β L X) (hg : IsDaviesGap L g) : specGap L = g := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have sym : (-L).IsSymmetric := hs
  have pos : (-L).IsPositive := ⟨sym, fun X => by
    change 0 ≤ (kmsInner β (-L X) X).re
    rw [hs]
    exact hp X⟩
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨-(g : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hg.eigenvalue.1.ne'),
      Module.End.hasEigenvalue_neg_iff.mp hg.eigenvalue.2, by simp⟩
  · rintro _ ⟨z, hz, he, rfl⟩
    have e : (-L).HasEigenvalue (-z) := Module.End.hasEigenvalue_neg_iff.mpr (by simpa)
    have realSpectrum {μ : ℂ} (hμ : (-L).HasEigenvalue μ) :
        ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = μ := by
      obtain ⟨i, hi⟩ := sym.exists_eigenvalues_eq rfl hμ
      exact ⟨_, pos.nonneg_eigenvalues rfl i, hi⟩
    obtain ⟨r, hr, hrμ⟩ := realSpectrum e
    have hne : r ≠ 0 := by
      rintro rfl
      exact hz (by simpa using hrμ.symm)
    have bound := hg.2 (show 0 < r ∧ (-L).HasEigenvalue (r : ℂ) from
      ⟨lt_of_le_of_ne hr hne.symm, hrμ.symm ▸ e⟩)
    have hreal : r = -z.re := by simpa using congrArg Complex.re hrμ
    exact hreal ▸ bound
theorem specGap_least_quotient {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-L X) Y = kmsInner β X (-L Y))
    (hp : ∀ X, 0 ≤ dirichlet β L X) {X : Op n} (hx : X ≠ 0)
    (ho : ∀ Y, L Y = 0 → kmsInner β Y X = 0) :
    IsLeast {r : ℝ | ∃ Y : Op n, Y ≠ 0 ∧
      (∀ A, L A = 0 → kmsInner β A Y = 0) ∧ r = dirichlet β L Y / kmsNormSq β Y}
      (specGap L) := by
  obtain ⟨g,hg,hmin⟩ := exists_isDaviesGap_kms_rayleigh (Hn_isHermitian n) β L
    (fun A B => by simpa only [← kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hs A B)
    (fun A => by simpa only [dirichlet, kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hp A)
    hx (fun A h => by simpa only [kmsInner_eq_gibbsKMS] using ho A h)
  rw [specGap_of_attained β L hs hp hg]
  simpa only [dirichlet, kmsNormSq, kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hmin
end PhaseDiagram
end
section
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
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]
end DaviesMissionPort
end
section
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
theorem rhoPow_commutes_Stot (n : ℕ) (β u : ℝ) (a : Fin 3) :
    Commute (rhoPow β u n) (Stot n a) := by
  have h : Commute (Hn n) (Stot n a) := (casimir_commutes n a).smul_left _
  exact ((h.smul_left _).exp_left).smul_left _
private theorem trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]
theorem trace_gibbs_Stot_z (n : ℕ) (β : ℝ) : (rhoPow β 1 n * Stot n 2).trace = 0 := by
  have h := trace_commutator _ _ (Stot n 1) (rhoPow_commutes_Stot n β 1 0)
  rw [(Stot_commutators n).1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
end DaviesMissionPort
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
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
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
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
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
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
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
variable [FiniteDimensional ℂ V]
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card
private theorem spinZ_diag {n : ℕ} (i : Fin n) :
    spinAt i 2 = diagonal (fun b ↦ (1 / 2 : ℂ) - if b i = true then 1 else 0) := by
  ext b t
  by_cases h : b = t
  · subst t
    cases he : b i <;> norm_num [spinAt,siteOp,pauli,he,Matrix.smul_apply]
  · by_cases ho : ∀ j ≠ i, b j = t j
    · have hi : b i ≠ t i := by
        intro he; apply h; funext j; by_cases hj : j = i
        · simpa [hj] using he
        · exact ho j hj
      simp [spinAt,siteOp,pauli,h,hi,Matrix.smul_apply]
    · simp [spinAt,siteOp,ho,h]
theorem magnetization_diagonal (n : ℕ) :
    Stot n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  have hs : Stot n 2 = ∑ i, spinAt i 2 := by simp [Stot,spinAt_eq_half,Finset.smul_sum]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_eq, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount]
    ring
  · simp [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_ne _ he]
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
end DaviesMissionPort
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMissionPort
private theorem kernel_orth_iff {n : ℕ} {L : Module.End ℂ (Op n)} (β : ℝ)
    (hk : ScalarKernel L) (Y : Op n) :
    (∀ A, L A = 0 → kmsInner β A Y = 0) ↔ kmsInner β 1 Y = 0 := by
  constructor
  · intro h
    exact h 1 ((hk 1).2 ⟨1, by simp⟩)
  · intro h A hA
    obtain ⟨c,rfl⟩ := (hk A).1 hA
    simpa [kmsInner] using congrArg (fun z : ℂ => star c * z) h
private def centeredQuotients {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n)) : Set ℝ :=
  {r | ∃ Y : Op n, Y ≠ 0 ∧ kmsInner β 1 Y = 0 ∧ r = dirichlet β L Y / kmsNormSq β Y}
private theorem filtered_gap_least {f : ℝ → ℂ} (hf : IsKMSFilter f) (β : ℝ)
    (n : ℕ) (hn : 1 ≤ n) : IsLeast (centeredQuotients β (LD β f n)) (specGap (LD β f n)) := by
  obtain ⟨hs,hp⟩ := filter_symmetric_positive (n := n) β hf.1
  have hk := filtered_scalar_kernel hf β n hn
  have hx : Stot n 2 ≠ 0 := by
    intro h
    have entry := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    simp [magnetization_diagonal, downCount] at entry
    omega
  have hc : kmsInner β 1 (Stot n 2) = 0 := by
    rw [kmsInner_one, DaviesPort.trace_gibbs_Stot_z]
  have hmin := specGap_least_quotient β (LD β f n) hs hp hx ((kernel_orth_iff β hk _).2 hc)
  simpa only [centeredQuotients, kernel_orth_iff β hk] using hmin
theorem general_davies_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (n : ℕ)
    (hn : 1 ≤ n) :
    (∀ X : Op n, cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
      dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X) ∧
    cStar f * specGap (LDM β n) ≤ specGap (LD β f n) ∧
      specGap (LD β f n) ≤ specGap (LDM β n) := by
  have bounds := filter_dirichlet_comparison f hf β n
  have hm : IsLeast (centeredQuotients β (LDM β n)) (specGap (LDM β n)) :=
    filtered_gap_least metropolis_KMS β n hn
  have hg := filtered_gap_least hf β n hn
  have nonneg (X : Op n) : 0 ≤ kmsNormSq β X := (missionKMSCore n β).re_inner_nonneg X
  have quotient (X : Op n) := div_le_div_of_nonneg_right (bounds X).1 (nonneg X)
  refine ⟨bounds, ?_, ?_⟩
  · obtain ⟨Y, hy, hc, hq⟩ := hg.1
    rw [hq]
    calc
      _ ≤ cStar f * (dirichlet β (LDM β n) Y / kmsNormSq β Y) :=
        mul_le_mul_of_nonneg_left (hm.2 ⟨Y,hy,hc,rfl⟩) hf.2.2.le
      _ ≤ _ := by simpa only [← mul_div_assoc] using quotient Y
  · obtain ⟨Y, hy, hc, hq⟩ := hm.1
    rw [hq]
    exact (hg.2 ⟨Y,hy,hc,rfl⟩).trans (div_le_div_of_nonneg_right (bounds Y).2
      (nonneg Y))
end PhaseDiagram
end
open MFHeisGibbs
theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 2 ≤ n) :
    (∀ X : Op n,
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
        dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X) ∧
    cStar f * specGap (LDM β n) ≤ specGap (LD β f n) ∧
      specGap (LD β f n) ≤ specGap (LDM β n) :=
  PhaseDiagram.general_davies_comparison f hf β n (by omega)
