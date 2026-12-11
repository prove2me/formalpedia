-- Prove2me | solution 1 for MFHeisGibbs.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:21:30.161318+00:00
-- url     : https://prove2.me/submissions/1bbdddfa-5d2d-4222-9871-1597dff7a3a0

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Theorems.hex_03.hex_e7.Thm_MFHeisGibbs_remark_1
noncomputable section
set_option maxHeartbeats 2400000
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
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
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
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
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
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp
private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]
end DaviesPort.SpinSymmetry
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
theorem rotation_sector_commutes {n : ℕ} : Rn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • ∑ a : Fin 3, Stot n a * Stot n a)
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  exact (show Commute X (Stot n a) from hX a).mul_right (hX a)
theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)
end MFHeisGibbs
end
section
namespace MFHeisGibbs
theorem sectorGap_comparison {n : ℕ} {β c : ℝ} {L K : Module.End ℂ (Op n)}
    (V : Set (Op n)) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ X ∈ V, c * dirichlet β L X ≤ dirichlet β K X ∧
      dirichlet β K X ≤ dirichlet β L X) :
    c * sectorGap β L V ≤ sectorGap β K V ∧ sectorGap β K V ≤ sectorGap β L V := by
  let I := {X : Op n // X ∈ V ∧ 0 < gibbsVar β X}
  let Q (T : Module.End ℂ (Op n)) (i : I) := dirichlet β T i.val / gibbsVar β i.val
  have form (T) : sectorGap β T V = sInf (Set.range (Q T)) := by
    unfold sectorGap
    congr 1
    ext r
    exact ⟨fun ⟨x, hx, hv, he⟩ => ⟨⟨x, hx, hv⟩, he.symm⟩,
      fun ⟨i, he⟩ => ⟨i.val, i.property.1, i.property.2, he.symm⟩⟩
  simp only [form]
  have comp (i : I) : c * Q L i ≤ Q K i ∧ Q K i ≤ Q L i := by
    obtain ⟨hl, hu⟩ := h i.val i.property.1
    dsimp [Q]
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right hl i.property.2.le,
      div_le_div_of_nonneg_right hu i.property.2.le⟩
  rcases eq_or_lt_of_le hc1 with rfl | hlt
  · have he : Q K = Q L := funext fun i => (comp i).2.antisymm (by simpa using (comp i).1)
    simp [he]
  have pos (j : I) : 0 ≤ Q L j := by
    by_contra! hn
    exact (not_lt_of_ge ((comp j).1.trans (comp j).2))
      (by nlinarith [mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hn)])
  have scaled (j : I) : 0 ≤ c * Q L j := mul_nonneg hc.le (pos j)
  change c * iInf (Q L) ≤ iInf (Q K) ∧ iInf (Q K) ≤ iInf (Q L)
  rw [Real.mul_iInf_of_nonneg hc.le]
  constructor
  · apply ciInf_mono ⟨0, ?_⟩ (fun j => (comp j).1)
    rintro _ ⟨j, rfl⟩
    exact scaled j
  · apply ciInf_mono ⟨0, ?_⟩ (fun j => (comp j).2)
    rintro _ ⟨j, rfl⟩
    exact (scaled j).trans (comp j).1
end MFHeisGibbs
end
section
namespace MFHeisGibbs
theorem commuting_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (β : ℝ) (n : ℕ)
    (h : ∀ X ∈ commH n,
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LC β f n) X ∧
        dirichlet β (LC β f n) X ≤ dirichlet β (LDM β n) X) :
    ∀ V ∈ ({Rn n, Pn n} : Set (Set (Op n))),
      cStar f * sectorGap β (LDM β n) V ≤ sectorGap β (LC β f n) V ∧
        sectorGap β (LC β f n) V ≤ sectorGap β (LDM β n) V := by
  have floor0 : cStar f ≤ ‖f 0‖ ^ 2 :=
    csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨0, show (0 : ℝ) ≤ 0 by rfl, rfl⟩
  have floor1 : cStar f ≤ 1 := floor0.trans (by
    simpa using (pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 0) 2))
  intro V hV
  apply sectorGap_comparison V hf.2.2 floor1
  intro X hX
  rcases Set.mem_insert_iff.mp hV with rfl | hP
  · exact h X (rotation_sector_commutes hX)
  · rcases Set.mem_singleton_iff.mp hP with rfl
    exact h X (permutation_sector_commutes hX)
end MFHeisGibbs
end
section
namespace PhaseDiagram
open MFHeisGibbs
theorem proposition_one_of_davies (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ)
    (n : ℕ) (hd : ∀ X : Op n,
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
        dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X) :
    (∀ X ∈ commH n,
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LC β f n) X ∧
        dirichlet β (LC β f n) X ≤ dirichlet β (LDM β n) X) ∧
    (∀ V ∈ ({Rn n, Pn n} : Set (Set (Op n))),
      cStar f * sectorGap β (LDM β n) V ≤ sectorGap β (LC β f n) V ∧
        sectorGap β (LC β f n) V ≤ sectorGap β (LDM β n) V) := by
  have hc (X : Op n) (hx : X ∈ commH n) :
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LC β f n) X ∧
        dirichlet β (LC β f n) X ≤ dirichlet β (LDM β n) X := by
    rw [coherent_eq_davies_commuting β f X hx]
    exact hd X
  exact ⟨hc, commuting_comparison hf β n hc⟩
end PhaseDiagram
end
open MFHeisGibbs
theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 2 ≤ n) :
    (∀ X ∈ commH n,
      cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LC β f n) X ∧
        dirichlet β (LC β f n) X ≤ dirichlet β (LDM β n) X) ∧
    (∀ V ∈ ({Rn n, Pn n} : Set (Set (Op n))),
      cStar f * sectorGap β (LDM β n) V ≤ sectorGap β (LC β f n) V ∧
        sectorGap β (LC β f n) V ≤ sectorGap β (LDM β n) V) :=
  PhaseDiagram.proposition_one_of_davies f hf β n (remark_1 f hf β hβ n hn).1
