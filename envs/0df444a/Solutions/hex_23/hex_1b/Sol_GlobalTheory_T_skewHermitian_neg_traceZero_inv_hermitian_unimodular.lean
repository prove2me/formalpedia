-- Prove2me | solution 1 for GlobalTheory.T.skewHermitian_neg_traceZero_inv_hermitian_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:13:10.71615+00:00
-- url     : https://prove2.me/submissions/86117b3d-2af0-4bee-84bb-9fb9292f7897

import Mathlib
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodularStatement
import Theorems.hex_1c.hex_68.Thm_Formalism_IndefR_Datum_Brg_star_purely_imaginary_eq_neg
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_46.hex_22.Thm_GlobalTheory_WeilSchrodingerHerm_mem_one_iff
import Theorems.hex_ea.hex_16.Thm_GlobalTheory_WeilSchrodingerHerm_sesq_apply
import Theorems.hex_b3.hex_0d.Thm_GlobalTheory_WeilSchrodingerSkew_det_J_ne_zero_skew
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_WeilSchrodingerSkew_herm_eq
import Theorems.hex_f7.hex_31.Thm_GlobalTheory_WeilSchrodingerSkew_herm_smul
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_WeilSchrodingerSkew_herm_swap
import Theorems.hex_84.hex_b2.Thm_GlobalTheory_WeilSchrodingerSkew_localLattice_isLattice
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_WeilSchrodingerSkew_psi_mem_iff
import Theorems.hex_53.hex_0f.Thm_GlobalTheory_WeilSchrodingerSkew_psi_smul
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_WeilSchrodingerSkew_sesq_psi
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_cc
import Theorems.hex_cb.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_localLattice_form_integral
import Theorems.hex_1b.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_dual_localLattice_of_forall
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
theorem latQ_isLattice {M N : Matrix (Fin k) (Fin k) D.host.E} (hMN : M * N = 1) (hNM : N * M = 1)
    (L' : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) (hL' : L'.IsLattice D.host.E) :
    (latQ D N L').IsLattice D.host.E := by
  classical
  have hback : ∀ x : Fin k → D.host.E, M *ᵥ star (star (N *ᵥ x)) = x := fun x => by
    rw [star_star, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hL'.fg
    refine ⟨s.image (fun a => M *ᵥ star a), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro y hy
      rw [Finset.coe_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact (psi_mem_iff D hNM a).2 (hs ▸ Submodule.subset_span ha)
    · intro x hx
      have hx' : star (N *ᵥ x) ∈ Submodule.span (𝓞 D.host.E) (s : Set (Fin k → D.host.E)) := hs.symm ▸ hx
      have key : ∀ a ∈ Submodule.span (𝓞 D.host.E) (s : Set (Fin k → D.host.E)),
          M *ᵥ star a ∈ Submodule.span (𝓞 D.host.E)
            ((s.image (fun a => M *ᵥ star a) : Finset (Fin k → D.host.E)) : Set (Fin k → D.host.E)) := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          apply Submodule.subset_span
          rw [Finset.coe_image]
          exact ⟨a, ha, rfl⟩
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [star_add, Matrix.mulVec_add]
          exact Submodule.add_mem _ iha ihb
        | smul c a _ ih =>
          rw [← algebraMap_smul D.host.E c a, psi_smul]
          have e : star (algebraMap (𝓞 D.host.E) D.host.E c) = algebraMap (𝓞 D.host.E) D.host.E (conjO D c) := rfl
          rw [e, algebraMap_smul]
          exact Submodule.smul_mem _ _ ih
      have := key _ hx'
      rwa [hback] at this
  · rw [eq_top_iff]
    intro x _
    have hx' : star (N *ᵥ x) ∈ Submodule.span D.host.E (L' : Set (Fin k → D.host.E)) := by
      rw [hL'.span_eq_top]; trivial
    have key : ∀ a ∈ Submodule.span D.host.E (L' : Set (Fin k → D.host.E)),
        M *ᵥ star a ∈ Submodule.span D.host.E ((latQ D N L' : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) :
          Set (Fin k → D.host.E)) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span ((psi_mem_iff D hNM a).2 ha)
      | zero => simp
      | add a b _ _ iha ihb =>
        rw [star_add, Matrix.mulVec_add]
        exact Submodule.add_mem _ iha ihb
      | smul c a _ ih =>
        rw [psi_smul]
        exact Submodule.smul_mem _ _ ih
    have := key _ hx'
    rwa [hback] at this
end GlobalTheory.WeilSchrodingerSkew
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
theorem mem_Dinv_iff (w : D.host.E) :
    w ∈ Dinv D ↔ ∀ o : 𝓞 D.host.E, IsIntegral ℤ (Algebra.trace ℚ D.host.E (o * w)) := by
  have h1 : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 := one_ne_zero
  rw [Dinv, FractionalIdeal.mem_dual h1]
  constructor
  · intro h o
    have h1 := h (o : D.host.E) ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩)
    rw [Algebra.traceForm_apply, mul_comm] at h1
    obtain ⟨q, hq⟩ := h1
    rw [← hq]
    exact isIntegral_algebraMap
  · intro h a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    rw [Algebra.traceForm_apply, mul_comm]
    exact IsIntegrallyClosed.isIntegral_iff.1 (h o)
end GlobalTheory.WeilSchrodingerSkew
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
variable (B : Base D.host.F D.host.E) {d : ℕ} (Y : Spc D.host.F D.host.E d) {r s : ℕ}
theorem skew_to_herm (hY : Y.IsSkew D.sp.cm.sig B r s) :
    IsUnit Y.J.det ∧ ∃ L : Submodule (𝓞 D.host.E) (Fin d → D.host.E), L.IsLattice D.host.E ∧
      (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).IsSymm ∧
      (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).Nondegenerate ∧
      Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)) L := by
  have hP : FactPrincipalDatum := Formalism.IndefR.Fin.factPrincipalDatum
  have hξ : D.host.xi0 ≠ 0 := Formalism.L2.Pj.cmHost_imaginaryGenerator_ne_zero hP D
  have hsξ : star D.host.xi0 = -D.host.xi0 := Formalism.IndefR.Datum.Brg.star_purely_imaginary_eq_neg
  have hdet : Y.J.det ≠ 0 := det_J_ne_zero_skew D B Y hY
  have hu : IsUnit Y.J.det := isUnit_iff_ne_zero.2 hdet
  have hsk : ∀ i j, star (Y.J j i) = -Y.J i j := fun i j => hY.skew i j
  have hJ : Y.Jᴴ = -Y.J := Matrix.ext fun i j => by
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    exact hsk i j
  refine ⟨hu, ?_⟩
  set ξ := D.host.xi0 with hξdef
  set G : Matrix (Fin d) (Fin d) D.host.E := -ξ • Y.J⁻¹ with hGdef
  set G' : Matrix (Fin d) (Fin d) D.host.E := ξ⁻¹ • Y.J with hG'def
  set M : Matrix (Fin d) (Fin d) D.host.E := (-ξ⁻¹) • Y.J with hMdef
  have hMN : M * G = 1 := by
    rw [hMdef, hGdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hu, neg_mul_neg,
      inv_mul_cancel₀ hξ, one_smul]
  have hNM : G * M = 1 := by
    rw [hMdef, hGdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hu, neg_mul_neg,
      mul_inv_cancel₀ hξ, one_smul]
  have hJinv : (Y.Jᴴ)⁻¹ = -Y.J⁻¹ := by
    rw [hJ]
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hu]
  have hGh : Gᴴ = G := by
    rw [hGdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_nonsing_inv, hJinv, star_neg, hsξ, neg_neg, smul_neg,
      neg_smul]
  have hsG : ∀ i j, star (G i j) = G j i := fun i j => by
    have := congrFun (congrFun hGh j) i
    rwa [Matrix.conjTranspose_apply] at this
  have hsG' : ∀ i j, star (G' i j) = G' j i := fun i j => by
    rw [hG'def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', star_inv₀, hsξ]
    have e : star (Y.J i j) = -Y.J j i := hsk j i
    rw [e, inv_neg, neg_mul_neg]
  have hMh : Mᴴ = -(ξ⁻¹ • Y.J) := by
    rw [hMdef, Matrix.conjTranspose_smul, hJ, star_neg, star_inv₀, hsξ, inv_neg, neg_neg, smul_neg]
  have hM : Mᴴ * G * M = -G' := by
    rw [hMh, hGdef, hMdef, hG'def]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [neg_mul_neg, inv_mul_cancel₀ hξ, one_smul]
  have hkey : ∀ a b : Fin d → D.host.E,
      GlobalTheory.WeilSchrodinger.sesq D G (M *ᵥ star b) (M *ᵥ star a) = -ReciprocityTheory.ChartRestriction.G.FD.herm G' b a := by
    intro a b
    rw [sesq_psi, hM, Matrix.neg_mulVec, dotProduct_neg, herm_eq]
  have hF : ∀ y, y ∈ Y.L ↔ ∀ z ∈ Y.L, ξ * ReciprocityTheory.ChartRestriction.G.FD.herm G' y z ∈ Dinv D := by
    intro y
    rw [hY.dual y]
    refine forall₂_congr fun z _ => ?_
    rw [hG'def, herm_smul, ← mul_assoc, mul_inv_cancel₀ hξ, one_mul, mem_Dinv_iff]
  have hdetG : G.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨latQ D G (lattice₂ D Y.L), latQ_isLattice D hMN hNM _ (localLattice_isLattice D hP Y.L hY.lat), ?_, ?_, ?_⟩
  ·
    refine ⟨fun x y => ?_⟩
    simp only [GlobalTheory.WeilSchrodingerHerm.sesq_apply, starRingEnd_apply, dotProduct, Matrix.mulVec, star_sum, star_mul',
      star_star, Pi.star_apply, hsG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ·
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h1 : star x ᵥ* G = 0 := by
        refine dotProduct_eq_zero _ fun v => ?_
        rw [← Matrix.dotProduct_mulVec, ← GlobalTheory.WeilSchrodingerHerm.sesq_apply]
        exact hx v
      have h2 : star x = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdetG h1
      simpa using congrArg star h2
    · have h1 : G *ᵥ y = 0 := by
        refine dotProduct_eq_zero _ fun v => ?_
        rw [dotProduct_comm]
        have := hy (star v)
        rwa [GlobalTheory.WeilSchrodingerHerm.sesq_apply, star_star] at this
      exact Matrix.eq_zero_of_mulVec_eq_zero hdetG h1
  ·
    show Formalism.E.hdual _ _ = _
    have hback : ∀ x : Fin d → D.host.E, M *ᵥ star (star (G *ᵥ x)) = x := fun x => by
      rw [star_star, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    ext x
    simp only [Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      GlobalTheory.WeilSchrodingerHerm.mem_one_iff]
    obtain ⟨a, rfl⟩ : ∃ a, x = M *ᵥ star a := ⟨star (G *ᵥ x), (hback x).symm⟩
    rw [psi_mem_iff D hNM]
    constructor
    · intro h
      apply mem_dual_localLattice_of_forall hP G' Y.L hF
      intro b hb
      have h1 := h _ ((psi_mem_iff D hNM b).2 hb)
      rw [hkey] at h1
      have h2 : IsIntegral ℤ (ReciprocityTheory.ChartRestriction.G.FD.herm G' b a) := by simpa using h1.neg
      rw [herm_swap D G' hsG' b a]
      exact int_cc D h2
    · intro ha y hy
      obtain ⟨b, rfl⟩ : ∃ b, y = M *ᵥ star b := ⟨star (G *ᵥ y), (hback y).symm⟩
      rw [psi_mem_iff D hNM] at hy
      rw [hkey]
      exact (localLattice_form_integral hP G' Y.L hF hy ha).neg
end GlobalTheory.WeilSchrodingerSkew
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem GlobalTheory.WeilSchrodingerSkew.main : ∀ (D : D7) (B : Base D.host.F D.host.E), B.IsGood D.sp.cm.sig →
    ∀ (d : ℕ) (Y : Spc D.host.F D.host.E d) (r s : ℕ), Y.IsSkew D.sp.cm.sig B r s →
      IsUnit Y.J.det ∧ ∃ L : Submodule (𝓞 D.host.E) (Fin d → D.host.E), L.IsLattice D.host.E ∧
        (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).IsSymm ∧
        (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).Nondegenerate ∧
        Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)) L :=
  fun D B _ _ Y _ _ hY => GlobalTheory.WeilSchrodingerSkew.skew_to_herm D B Y hY
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (B : Base D.host.F D.host.E), B.IsGood D.sp.cm.sig →
    ∀ (d : ℕ) (Y : Spc D.host.F D.host.E d) (r s : ℕ), Y.IsSkew D.sp.cm.sig B r s →
      IsUnit Y.J.det ∧ ∃ L : Submodule (𝓞 D.host.E) (Fin d → D.host.E), L.IsLattice D.host.E ∧
        (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).IsSymm ∧
        (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).Nondegenerate ∧
        Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)) L := by
  first | exact @GlobalTheory.WeilSchrodingerSkew.main | exact GlobalTheory.WeilSchrodingerSkew.main | (intros; apply GlobalTheory.WeilSchrodingerSkew.main <;> assumption)
