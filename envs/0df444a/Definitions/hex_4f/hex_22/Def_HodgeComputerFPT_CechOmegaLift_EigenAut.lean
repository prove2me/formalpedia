-- Prove2me | Definitions.hex_4f.hex_22.Def_HodgeComputerFPT_CechOmegaLift_EigenAut
-- name    : HodgeComputerFPT_CechOmegaLift_EigenAut
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:51.145035+00:00
-- url     : https://prove2.me/theorems/4f224f75-b24e-5a60-8621-313f8ede1209
-- title:
--   HodgeComputer definitions: CechOmegaLift EigenAut
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_EigenAut` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_9c.hex_52.Def_HodgeComputerFPT_CechOmegaLift_Eigen
import Theorems.hex_f0.hex_32.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_eigen_diag

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section GeneralCY3

open FptNormContactMap

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

section EigenvaluesAndRestriction

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

theorem irrelevant_le_map_of_bij {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ : Function.Bijective φ) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
      (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_diag.irrelevant_le_map_of_bij hH hφ

theorem projMap_comp_sTH {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c)) :
    projMapTH hH φ hφ_irr ≫ sTH hH = sTH hH :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_diag.projMap_comp_sTH hH hφ_irr hφ_K

theorem diagAut_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (hdR : ∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s)
    (hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i) :
    H_dR_pullback (projMap_comp_sTH hH hφ_irr hφ_K) ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    (μ * ∏ s : Fin 5, c s) • omegaR_class hH hP4 h6 hSmooth :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_diag.diagAut_pullback_omegaR
    hH hP4 h6 hSmooth φ hφ_irr hφ_K c cinv hc μ hZ hG hR hdR hdG (projMap_comp_sTH hH hφ_irr hφ_K)

def omegaAutGraded (ζ : K) (hζ : ζ ^ 3 = 1) :
    CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H where
  __ := (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).toRingHom
  map_mem := fun {d x} hx => by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1; split_ifs at hx1 ⊢
      · change (ζ • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have hm := (MvPolynomial.isHomogeneous_C (Fin 4) ζ).mul hx1
        rwa [zero_add] at hm
      · change ζ • x.p1 = 0; rw [hx1, smul_zero]
    · have hx2 := hx.2.2; split_ifs at hx2 ⊢
      · change (ζ ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have hm := (MvPolynomial.isHomogeneous_C (Fin 4) (ζ ^ 2)).mul hx2
        rwa [zero_add] at hm
      · change ζ ^ 2 • x.p2 = 0; rw [hx2, smul_zero]

lemma omegaAutGraded_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) (p : MvPolynomial (Fin 4) K) :
    omegaAutGraded (H := H) ζ hζ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase p :=
  CyclicGradRing.ext rfl (smul_zero _) (smul_zero _)

lemma omegaAutGraded_uGen (ζ : K) (hζ : ζ ^ 3 = 1) :
    omegaAutGraded (H := H) ζ hζ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen :=
  CyclicGradRing.ext (smul_zero _).symm (by change ζ • (1 : MvPolynomial (Fin 4) K) = ζ • 1; rfl)
    (by change (ζ ^ 2) • (0 : MvPolynomial (Fin 4) K) = ζ • 0; rw [smul_zero, smul_zero])

def sigmaAutGraded (hH_even : CyclicGradRing.sigmaPoly K H = H) :
    CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H where
  __ := (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).toRingHom
  map_mem := fun {d x} hx => by
    have hsig_hom : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous n →
        (CyclicGradRing.sigmaPoly K p).IsHomogeneous n := by
      intro n p hp
      rw [p.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
      have hmon : CyclicGradRing.sigmaPoly K (MvPolynomial.monomial m (p.coeff m)) =
          MvPolynomial.monomial m (((-1 : K) ^ (m 2 + m 3)) * p.coeff m) := by
        change MvPolynomial.aeval _ (MvPolynomial.monomial m (p.coeff m)) = _
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
          show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
        rw [neg_pow, neg_pow, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
          MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1, pow_add]
        ring
      rw [hmon]
      apply MvPolynomial.isHomogeneous_monomial
      have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
      change ∑ i ∈ m.support, m i = n
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg
    refine ⟨hsig_hom d x.p0 hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1; split_ifs at hx1 ⊢
      · exact hsig_hom (d - 2) x.p1 hx1
      · change CyclicGradRing.sigmaPoly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2; split_ifs at hx2 ⊢
      · exact hsig_hom (d - 4) x.p2 hx2
      · change CyclicGradRing.sigmaPoly K x.p2 = 0; rw [hx2, map_zero]

lemma sigmaAutGraded_ofBase (hH_even : CyclicGradRing.sigmaPoly K H = H)
    (p : MvPolynomial (Fin 4) K) :
    sigmaAutGraded (H := H) hH_even (CyclicGradRing.ofBase p) =
      CyclicGradRing.ofBase (CyclicGradRing.sigmaPoly K p) :=
  CyclicGradRing.ext rfl (map_zero _) (map_zero _)

lemma sigmaAutGraded_uGen (hH_even : CyclicGradRing.sigmaPoly K H = H) :
    sigmaAutGraded (H := H) hH_even CyclicGradRing.uGen = CyclicGradRing.uGen :=
  CyclicGradRing.ext (map_zero _) (map_one _) (map_zero _)

theorem basicOpen_ofBase_H_eq_G4 (h3 : IsUnit (3 : K)) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H) =
      Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ext x
  simp only [Proj.mem_basicOpen, SetLike.mem_coe, G_hom_last]
  have hiff : CyclicGradRing.ofBase (H := H) H ∈ x.asHomogeneousIdeal.toIdeal ↔
      (3 : K) • CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
    constructor
    · intro hH_mem
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [CyclicGradRing.uGen_cube]; exact neg_mem hH_mem
      have hu := x.isPrime.mem_of_pow_mem 3 hu3
      rw [Algebra.smul_def, pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hu)
    · intro h3u2
      have hu2 : CyclicGradRing.uGen ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
        have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
          (algebraMap K (CyclicGradRing K H) h3.unit⁻¹.1) h3u2
        rwa [← Algebra.smul_def, smul_smul, h3.val_inv_mul, one_smul] at hsm
      have hu := x.isPrime.mem_of_pow_mem 2 hu2
      have hu3 : CyclicGradRing.uGen ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [pow_succ]; exact Ideal.mul_mem_left _ _ hu
      rw [CyclicGradRing.uGen_cube] at hu3
      simpa using neg_mem hu3
  exact not_congr hiff

def idx4to16 (k : Fin 4) : Fin 16 :=
  idx16Equiv.symm ⟨(4, k), by change (4 : ℕ) ≠ k.val; have := k.isLt; omega⟩

lemma idxI_idx4to16 (k : Fin 4) : idxI (idx4to16 k) = 4 := by
  simp [idxI, idx4to16]

lemma idxK_idx4to16 (k : Fin 4) : idxK (idx4to16 k) = k := by
  simp [idxK, idx4to16]

/-- The affine open complement `U_H^T = π⁻¹(U_H) = D_+(ofBase H) = D_+(G_4) ⊂ T_H`. -/
def UHT : (THScheme hH).Opens :=
  letI := CyclicGradRing.gradedRing hH
  Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H)

/-- The 4-open affine cover `{D_+(G_4 · x_k)}` of `U_H^T` as a subcover of `cov16`. -/
def cov4UH (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    FinAffineCover (UHT hH).toScheme where
  m := 4
  open_ k := (UHT hH).ι ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (idx4to16 k)
  isAffine k := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    have h3 : IsUnit (3 : K) :=
      isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
    have hle : (cov16 hH h6 hSmooth).open_ (idx4to16 k) ≤ UHT hH := by
      change Proj.basicOpen (CyclicGradRing.grade K H)
          (G_hom H (idxI (idx4to16 k)) * Z_hom H (idxK (idx4to16 k)).castSucc) ≤
        Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H)
      rw [idxI_idx4to16, idxK_idx4to16, basicOpen_ofBase_H_eq_G4 hH h3]
      exact Proj.basicOpen_mono (CyclicGradRing.grade K H) _ _ ⟨Z_hom H k.castSucc, rfl⟩
    exact ((cov16 hH h6 hSmooth).isAffine (idx4to16 k)).preimage_of_isOpenImmersion (UHT hH).ι
      (by rw [Scheme.Opens.opensRange_ι]; exact hle)
  covers := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    have h3 : IsUnit (3 : K) :=
      isUnit_of_mul_isUnit_right (show IsUnit ((2 : K) * 3) by rw [show (2 : K) * 3 = 6 by ring]; exact h6)
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hxG4 : G_hom H 4 ∉ x.1.asHomogeneousIdeal.toIdeal := by
      have hxH : x.1 ∈ Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase H) := x.2
      rw [basicOpen_ofBase_H_eq_G4 hH h3, Proj.mem_basicOpen] at hxH
      exact hxH
    have hexK : ∃ k : Fin 4, Z_hom H k.castSucc ∉ x.1.asHomogeneousIdeal.toIdeal := by
      have hxCov : x.1 ∈ ⨆ α : Fin (cov16 hH h6 hSmooth).m, (cov16 hH h6 hSmooth).open_ α := by
        rw [(cov16 hH h6 hSmooth).covers]; trivial
      obtain ⟨α, hα⟩ := Opens.mem_iSup.mp hxCov
      refine ⟨idxK α, ?_⟩
      exact (Proj.mem_basicOpen _ _ x.1).mp (basicOpen_gk_le_Z hH (idxI α) (idxK α) hα)
    obtain ⟨k, hk⟩ := hexK
    refine ⟨k, ?_⟩
    rw [Scheme.Hom.mem_preimage]
    change x.1 ∈ Proj.basicOpen (CyclicGradRing.grade K H)
      (G_hom H (idxI (idx4to16 k)) * Z_hom H (idxK (idx4to16 k)).castSucc)
    rw [idxI_idx4to16, idxK_idx4to16, Proj.mem_basicOpen]
    intro hmem
    rcases x.1.isPrime.mem_or_mem hmem with h1 | h2
    · exact hxG4 h1
    · exact hk h2

end EigenvaluesAndRestriction

end SmoothThreefold

/-- Bundled Part 3B `ω_T` / `σ_T` eigenvalues & `U_H^T` restriction theorems. -/
structure EigenAutBundle : Prop where
  omegaAutTH_pullback_omegaR : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (ζ : K) (hζ : ζ ^ 3 = 1),
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := omegaAutGraded (H := H) ζ hζ)
          (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective)
        (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a)))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    (ζ ^ 2) • omegaR_class hH hP4 h6 hSmooth
  sigmaAutTH_pullback_omegaR : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (hH_even : CyclicGradRing.sigmaPoly K H = H)
    (_hP4_odd : CyclicGradRing.sigmaPoly K P4 = -P4),
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := sigmaAutGraded (H := H) hH_even)
          (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).bijective)
        (fun a => (sigmaAutGraded_ofBase (H := H) hH_even (MvPolynomial.C a)).trans
          (congrArg CyclicGradRing.ofBase ((CyclicGradRing.sigmaPoly K).commutes a))))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    -(omegaR_class hH hP4 h6 hSmooth)
  omegaSec_four_four : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)),
    omegaSec hH hP4 4 4 k hU hU = 0
  tauSec_four_eq : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)),
    let hUZ := hU.trans (basicOpen_gk_le_Z hH 4 k)
    let A := Sec (sTH hH) U
    ((9 : A) * (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H) ^ 2) •
      tauSec hH hP4 4 k hU =
    (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4 * (zSec hH k hUZ 4) ^ 2) •
      PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4
  PhiForm_four_on_chart : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    let A := Sec (sTH hH) U
    let Dz : Fin 4 → KaehlerDifferential K A := fun j =>
      KaehlerDifferential.D K A (zSec hH k hU j.castSucc)
    (PhiForm (zSec hH k hU) (fun s => KaehlerDifferential.D K A (zSec hH k hU s)) 4).1 =
    -((-1 : ℤ) ^ k.1 • (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2))))
  omegaR_restrict_cov4UH_two_one : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin 4),
    (pullbackChainMap (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 1 ⟨rfl⟩ α = 0

end GeneralCY3

end FptCechOmegaLift


