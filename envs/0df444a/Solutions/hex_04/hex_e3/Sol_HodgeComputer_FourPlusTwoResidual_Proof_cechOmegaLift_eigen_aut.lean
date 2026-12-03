-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:43:10.218005+00:00
-- url     : https://prove2.me/submissions/84af156a-dca2-4e1a-b889-75c5b6a69566

import Definitions.hex_4f.hex_22.Def_HodgeComputerFPT_CechOmegaLift_EigenAut

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section EigenAutProof

open FptNormContactMap

section SmoothThreefoldProof

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

section EigenAutSec

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

private lemma pullbackChainMap_f_apply {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (covX : FinAffineCover X) (covY : FinAffineCover Y)
    (ρ : Fin covX.m → Fin covY.m)
    (hf_cov : ∀ i : Fin covX.m, covX.open_ i ≤ f ⁻¹ᵁ covY.open_ (ρ i))
    (n p q : ℕ) (h : PLift (p + q = n))
    (x : (cechDeRhamBicomplex sY covY).totObj n) (α : Fin (q + 1) → Fin covX.m)
    (hinter : covX.inter α ≤ f ⁻¹ᵁ covY.inter (ρ ∘ α)) :
    let x' : (cechDeRhamComplex sY covY).obj (Int.ofNat n) := x
    ((pullbackChainMap hf covX covY ρ hf_cov).f (Int.ofNat n) x' : (cechDeRhamBicomplex sX covX).totObj n) p q h α =
      deRhamMap (secPullback hf hinter) p (x p q h (ρ ∘ α)) := rfl

theorem omegaAutTH_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := omegaAutGraded (H := H) ζ hζ)
          (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective)
        (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a)))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    (ζ ^ 2) • omegaR_class hH hP4 h6 hSmooth := by
  let φ := omegaAutGraded (H := H) ζ hζ
  have hφ_base : ∀ p, φ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase p :=
    omegaAutGraded_ofBase (H := H) ζ hζ
  have hφ_u : φ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen :=
    omegaAutGraded_uGen (H := H) ζ hζ
  have hζ3 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
  have hζ4 : ζ ^ 2 * ζ ^ 2 = ζ := by
    calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ, one_mul]
  let c : Fin 5 → K := ![1, 1, 1, 1, ζ]
  let cinv : Fin 5 → K := ![1, 1, 1, 1, ζ ^ 2]
  have hc : ∀ s, c s * cinv s = 1 := fun s => by fin_cases s <;> simp [c, cinv, hζ3]
  have hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ CyclicGradRing.uGen = ζ • CyclicGradRing.uGen; exact hφ_u
    · have hcj : c j.castSucc = 1 := by fin_cases j <;> rfl
      rw [Z_hom_castSucc, hcj, hφ_base, one_smul]
  have hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((3 : K) • CyclicGradRing.uGen ^ 2) = (ζ ^ 2) • ((3 : K) • CyclicGradRing.uGen ^ 2)
      rw [show (3 : K) • (CyclicGradRing.uGen (H := H) ^ 2) =
        CyclicGradRing.ofBase (MvPolynomial.C (3 : K)) * CyclicGradRing.uGen ^ 2 from (Algebra.smul_def _ _),
        map_mul, map_pow, hφ_base, hφ_u, smul_pow, Algebra.mul_smul_comm]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      rw [G_hom_castSucc, hcj, hφ_base, one_smul]
  have hR : φ (R_hom H P4) = ζ • R_hom H P4 := by
    change φ (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen) = ζ • (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen)
    rw [map_mul, hφ_base, hφ_u, Algebra.mul_smul_comm]
  have hdR : ∀ s, φ (R_deriv H P4 s) = (ζ * cinv s) • R_deriv H P4 s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ (CyclicGradRing.ofBase P4) = (ζ * ζ ^ 2) • CyclicGradRing.ofBase P4
      rw [hφ_base, hζ3, one_smul]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      rw [R_deriv_castSucc, hcj, mul_one, map_mul, hφ_base, hφ_u, Algebra.mul_smul_comm]
  have hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((6 : K) • CyclicGradRing.uGen) = (ζ ^ 2 * ζ ^ 2) • ((6 : K) • CyclicGradRing.uGen)
      rw [show (6 : K) • CyclicGradRing.uGen (H := H) =
        CyclicGradRing.ofBase (MvPolynomial.C (6 : K)) * CyclicGradRing.uGen from (Algebra.smul_def _ _),
        map_mul, hφ_base, hφ_u, hζ4, Algebra.mul_smul_comm]
    · have hcj : cinv j.castSucc = 1 := by fin_cases j <;> rfl
      have hGjj : G_deriv H j.castSucc j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv j H)) := by
        simp [G_deriv]
      rw [hGjj, hcj, mul_one, hφ_base, one_smul]
  have heig := diagAut_pullback_omegaR hH hP4 h6 hSmooth (omegaAutGraded (H := H) ζ hζ)
    (irrelevant_le_map_of_bij hH (φ := omegaAutGraded (H := H) ζ hζ)
      (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective)
    (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a))
    c cinv hc ζ hZ hG hR hdR hdG
  have hprod : ζ * ∏ s : Fin 5, c s = ζ ^ 2 := by
    rw [Fin.prod_univ_five]; simp [c, sq]
  rwa [hprod] at heig

private lemma pderiv_sigmaPoly {K : Type*} [CommRing K] (j : Fin 4) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.pderiv j (CyclicGradRing.sigmaPoly K p) =
      (if j.val < 2 then (1 : K) else (-1 : K)) • CyclicGradRing.sigmaPoly K (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : CyclicGradRing.sigmaPoly K (MvPolynomial.C a) = MvPolynomial.C a :=
      (CyclicGradRing.sigmaPoly K).commutes a
    simp [hC]
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | mul_X u i ih =>
    have hXi : CyclicGradRing.sigmaPoly K (MvPolynomial.X i) =
        (if i.val < 2 then (1 : K) else (-1 : K)) • MvPolynomial.X i := by
      change MvPolynomial.aeval _ (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
      by_cases hi : i.val < 2 <;> simp [hi]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hXi, ih,
      MvPolynomial.pderiv_X, (MvPolynomial.pderiv j).map_smul, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_one, map_one, smul_add]
      by_cases hi : i.val < 2 <;> simp [hi]
    · simp only [Pi.single_eq_of_ne hij, mul_zero, map_zero, zero_add, smul_zero]
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [hi, hj]

theorem sigmaAutTH_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (hH_even : CyclicGradRing.sigmaPoly K H = H)
    (hP4_odd : CyclicGradRing.sigmaPoly K P4 = -P4) :
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := sigmaAutGraded (H := H) hH_even)
          (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).bijective)
        (fun a => (sigmaAutGraded_ofBase (H := H) hH_even (MvPolynomial.C a)).trans
          (congrArg CyclicGradRing.ofBase ((CyclicGradRing.sigmaPoly K).commutes a))))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    -(omegaR_class hH hP4 h6 hSmooth) := by
  let φ := sigmaAutGraded (H := H) hH_even
  have hφ_base : ∀ p, φ (CyclicGradRing.ofBase p) = CyclicGradRing.ofBase (CyclicGradRing.sigmaPoly K p) :=
    sigmaAutGraded_ofBase (H := H) hH_even
  have hφ_u : φ CyclicGradRing.uGen = CyclicGradRing.uGen :=
    sigmaAutGraded_uGen (H := H) hH_even
  have hofBase_smul : ∀ (a : K) (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.ofBase (H := H) (a • p) = a • CyclicGradRing.ofBase (H := H) p := fun a p =>
    CyclicGradRing.ext rfl (smul_zero _).symm (smul_zero _).symm
  have hofBase_neg : ∀ (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.ofBase (H := H) (-p) = (-1 : K) • CyclicGradRing.ofBase (H := H) p := fun p => by
    rw [← neg_one_smul K p, hofBase_smul]
  let c : Fin 5 → K := ![1, 1, -1, -1, 1]
  have hc : ∀ s, c s * c s = 1 := fun s => by fin_cases s <;> simp [c]
  have hsig_X : ∀ j : Fin 4, CyclicGradRing.sigmaPoly K (MvPolynomial.X j) =
      c j.castSucc • MvPolynomial.X j := fun j => by
    change MvPolynomial.aeval _ (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X]
    fin_cases j <;> simp [c]
  have hsig_pderiv : ∀ (j : Fin 4) (p : MvPolynomial (Fin 4) K),
      CyclicGradRing.sigmaPoly K (MvPolynomial.pderiv j p) =
        c j.castSucc • MvPolynomial.pderiv j (CyclicGradRing.sigmaPoly K p) := fun j p => by
    have h1 := pderiv_sigmaPoly j p
    have hc_eq : (if j.val < 2 then (1 : K) else (-1 : K)) = c j.castSucc := by fin_cases j <;> simp [c]
    have hsq : c j.castSucc * c j.castSucc = 1 := hc j.castSucc
    rw [hc_eq] at h1
    have h2 := congrArg (fun q => c j.castSucc • q) h1
    rw [smul_smul, hsq, one_smul] at h2
    exact h2.symm
  have hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ CyclicGradRing.uGen = (1 : K) • CyclicGradRing.uGen; rw [hφ_u, one_smul]
    · rw [Z_hom_castSucc, hφ_base, hsig_X j, hofBase_smul]
  have hG : ∀ i, φ (G_hom H i) = c i • G_hom H i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((3 : K) • CyclicGradRing.uGen ^ 2) = (1 : K) • ((3 : K) • CyclicGradRing.uGen ^ 2)
      rw [show (3 : K) • (CyclicGradRing.uGen (H := H) ^ 2) =
        CyclicGradRing.ofBase (MvPolynomial.C (3 : K)) * CyclicGradRing.uGen ^ 2 from (Algebra.smul_def _ _),
        map_mul, map_pow, hφ_base,
        show CyclicGradRing.sigmaPoly K (MvPolynomial.C (3 : K)) = MvPolynomial.C 3 from (CyclicGradRing.sigmaPoly K).commutes 3,
        hφ_u, one_smul]
    · rw [G_hom_castSucc, hφ_base, hsig_pderiv j H, hH_even, hofBase_smul]
  have hR : φ (R_hom H P4) = (-1 : K) • R_hom H P4 := by
    change φ (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen) =
      (-1 : K) • (CyclicGradRing.ofBase P4 * CyclicGradRing.uGen)
    rw [map_mul, hφ_base, hP4_odd, hofBase_neg, hφ_u, Algebra.smul_mul_assoc]
  have hdR : ∀ s, φ (R_deriv H P4 s) = ((-1 : K) * c s) • R_deriv H P4 s := fun s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change φ (CyclicGradRing.ofBase P4) = ((-1 : K) * 1) • CyclicGradRing.ofBase P4
      rw [hφ_base, hP4_odd, hofBase_neg, mul_one]
    · rw [R_deriv_castSucc, map_mul, hφ_base, hsig_pderiv j P4, hP4_odd, map_neg, smul_neg,
        hofBase_neg, hofBase_smul, hφ_u, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul]
  have hdG : ∀ i, φ (G_deriv H i i) = (c i * c i) • G_deriv H i i := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change φ ((6 : K) • CyclicGradRing.uGen) = ((1 : K) * 1) • ((6 : K) • CyclicGradRing.uGen)
      rw [show (6 : K) • CyclicGradRing.uGen (H := H) =
        CyclicGradRing.ofBase (MvPolynomial.C (6 : K)) * CyclicGradRing.uGen from (Algebra.smul_def _ _),
        map_mul, hφ_base,
        show CyclicGradRing.sigmaPoly K (MvPolynomial.C (6 : K)) = MvPolynomial.C 6 from (CyclicGradRing.sigmaPoly K).commutes 6,
        hφ_u, mul_one, one_smul]
    · have hGjj : G_deriv H j.castSucc j.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv j H)) := by
        simp [G_deriv]
      rw [hGjj, hφ_base, hsig_pderiv j, hsig_pderiv j H, hH_even, (MvPolynomial.pderiv j).map_smul,
        smul_smul, hofBase_smul]
  have heig := diagAut_pullback_omegaR hH hP4 h6 hSmooth (sigmaAutGraded (H := H) hH_even)
    (irrelevant_le_map_of_bij hH (φ := sigmaAutGraded (H := H) hH_even)
      (CyclicGradRing.sigmaAut (K := K) (H := H) hH_even).bijective)
    (fun a => (sigmaAutGraded_ofBase (H := H) hH_even (MvPolynomial.C a)).trans
      (congrArg CyclicGradRing.ofBase ((CyclicGradRing.sigmaPoly K).commutes a)))
    c c hc (-1 : K) hZ hG hR hdR hdG
  have hprod : (-1 : K) * ∏ s : Fin 5, c s = -1 := by
    rw [Fin.prod_univ_five]; simp [c]
  rw [hprod, neg_one_smul] at heig
  exact heig

theorem omegaSec_four_four (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    omegaSec hH hP4 4 4 k hU hU = 0 := by
  unfold omegaSec; dsimp only
  rw [ThetaForm_self, smul_zero]

theorem tauSec_four_eq (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    let hUZ := hU.trans (basicOpen_gk_le_Z hH 4 k)
    let A := Sec (sTH hH) U
    ((9 : A) * (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H) ^ 2) •
      tauSec hH hP4 4 k hU =
    (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4 * (zSec hH k hUZ 4) ^ 2) •
      PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4 := by
  intro hUZ A
  unfold tauSec
  rw [smul_smul]
  refine congrArg (· • PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4) ?_
  have hH_eq : MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H =
      -(zSec hH k hUZ 4) ^ 3 :=
    eq_neg_of_add_eq_zero_right (hypersurf_zSec hH k hUZ)
  have hG4 : GSec hH k hUZ 4 = (3 : A) * (zSec hH k hUZ 4) ^ 2 := by
    rw [GSec_last, Algebra.smul_def, map_ofNat]
  have hdG4 : dGSec hH k hUZ 4 4 = (6 : A) * zSec hH k hUZ 4 := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    unfold dGSec zSec
    have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = wt5 (4 : Fin 5) := by decide
    have heq : G_deriv H 4 4 = (6 : K) • Z_hom H 4 := by simp [G_deriv, Z_hom_last]
    rw [secOf_congr_deg hH k hUZ hdeg heq _ ((CyclicGradRing.grade K H _).smul_mem 6 (Z_hom_mem H 4)),
      secOf_smul, Algebra.smul_def, map_ofNat]
  have h1 : (3 : A) * (zSec hH k hUZ 4) ^ 2 * GInvSec hH 4 k hU = 1 := by
    rw [← hG4]; exact GSec_mul_GInvSec hH 4 k hU
  rw [hH_eq, dRSec_last, RSec_eq_aeval_mul, hdG4]
  let P := MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4
  let u := zSec hH k hUZ 4
  let g := GInvSec hH 4 k hU
  change (9 : A) * (-u ^ 3) ^ 2 * -(P * g ^ 2 - P * u * ((6 : A) * u) * g ^ 3) = P * u ^ 2
  have h1' : (3 : A) * u ^ 2 * g = 1 := h1
  have hsq : (3 * u ^ 2 * g) ^ 2 = 1 := by rw [h1', one_pow]
  have hcu : (3 * u ^ 2 * g) ^ 3 = 1 := by rw [h1', one_pow]
  linear_combination (-P * u ^ 2) * hsq + (2 * P * u ^ 2) * hcu

private lemma eps5_id_val : eps5 ![0, 1, 2, 3, 4] = 1 := by
  have heq : (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) = id := by funext i; fin_cases i <;> rfl
  rw [heq]; unfold eps5
  have hb : Function.Bijective (id : Fin 5 → Fin 5) := Function.bijective_id
  simp only [hb, ↓reduceDIte]
  have h1 : Equiv.ofBijective (id : Fin 5 → Fin 5) hb = 1 := by ext i; rfl
  rw [h1, map_one]; rfl

private lemma eps5_chart4 (k : Fin 4) :
    eps5 ![k.castSucc, 4, (k.succAbove 0).castSucc, (k.succAbove 1).castSucc, (k.succAbove 2).castSucc] =
      -((-1 : ℤ) ^ k.1) := by
  have h0 : eps5 ![0, 4, 1, 2, 3] = -1 := by
    have h1 := eps5_swap_34 0 1 2 3 4
    have h2 := eps5_swap_23 0 1 2 4 3
    have h3 := eps5_swap_12 0 1 4 2 3
    rw [h3, h2, h1, eps5_id_val]; norm_num
  have h1 : eps5 ![1, 4, 0, 2, 3] = 1 := by
    rw [eps5_swap_02 0 4 1 2 3, h0]; norm_num
  have h2 : eps5 ![2, 4, 0, 1, 3] = -1 := by
    rw [eps5_swap_03 1 4 0 2 3, h1]
  have h3 : eps5 ![3, 4, 0, 1, 2] = 1 := by
    rw [eps5_swap_04 2 4 0 1 3, h2]; norm_num
  fin_cases k
  · exact h0
  · change eps5 ![1, 4, (Fin.succAbove 1 0).castSucc, (Fin.succAbove 1 1).castSucc, (Fin.succAbove 1 2).castSucc] = _
    rw [show (Fin.succAbove (1 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (1 : Fin 4) 1).castSucc = (2 : Fin 5) by decide,
      show (Fin.succAbove (1 : Fin 4) 2).castSucc = (3 : Fin 5) by decide]
    simpa using h1
  · change eps5 ![2, 4, (Fin.succAbove 2 0).castSucc, (Fin.succAbove 2 1).castSucc, (Fin.succAbove 2 2).castSucc] = _
    rw [show (Fin.succAbove (2 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (2 : Fin 4) 1).castSucc = (1 : Fin 5) by decide,
      show (Fin.succAbove (2 : Fin 4) 2).castSucc = (3 : Fin 5) by decide]
    simpa using h2
  · change eps5 ![3, 4, (Fin.succAbove 3 0).castSucc, (Fin.succAbove 3 1).castSucc, (Fin.succAbove 3 2).castSucc] = _
    rw [show (Fin.succAbove (3 : Fin 4) 0).castSucc = (0 : Fin 5) by decide,
      show (Fin.succAbove (3 : Fin 4) 1).castSucc = (1 : Fin 5) by decide,
      show (Fin.succAbove (3 : Fin 4) 2).castSucc = (2 : Fin 5) by decide]
    simpa using h3

private lemma fin5_triple_mem_or_eq (k : Fin 4) (p q r : Fin 5)
    (hord : p < q ∧ q < r)
    (hne : p ≠ (k.succAbove 0).castSucc ∨ q ≠ (k.succAbove 1).castSucc ∨ r ≠ (k.succAbove 2).castSucc) :
    p = 4 ∨ q = 4 ∨ r = 4 ∨ p = k.castSucc ∨ q = k.castSucc ∨ r = k.castSucc := by
  rcases hord with ⟨hpq, hqr⟩
  simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc] at hpq hqr hne ⊢
  fin_cases k <;> simp only [Fin.succAbove] at hne ⊢ <;> dsimp at hne ⊢ <;> omega

private lemma fin5_mem_or_eq (k : Fin 4) (m : Fin 5) (hmk : m ≠ k.castSucc) :
    m = 4 ∨ m = (k.succAbove 0).castSucc ∨ m = (k.succAbove 1).castSucc ∨ m = (k.succAbove 2).castSucc := by
  simp only [Fin.ext_iff, Fin.val_castSucc] at hmk ⊢
  fin_cases k <;> simp only [Fin.succAbove] at hmk ⊢ <;> dsimp at hmk ⊢ <;> omega

/-- Exact formula for `Φ_4(z, dz)` on chart `k : Fin 4` (where `z_k = 1`, `dz_k = 0`):
`Φ_4(z, dz) = -((-1)^k • dz_{p} ∧ dz_{q} ∧ dz_{r})` where `(p < q < r)` is `Fin 4 \ {k}`! -/
theorem PhiForm_four_on_chart (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    let A := Sec (sTH hH) U
    let Dz : Fin 4 → KaehlerDifferential K A := fun j =>
      KaehlerDifferential.D K A (zSec hH k hU j.castSucc)
    (PhiForm (zSec hH k hU) (fun s => KaehlerDifferential.D K A (zSec hH k hU s)) 4).1 =
    -((-1 : ℤ) ^ k.1 • (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2)))) := by
  intro A Dz
  have hzk : zSec hH k hU k.castSucc = 1 := zSec_self hH k hU
  have hDzk : KaehlerDifferential.D K A (zSec hH k hU k.castSucc) = 0 := by
    rw [hzk, Derivation.map_one_eq_zero]
  rw [PhiForm, sumTriples_val]
  let p0 : Fin 5 := (k.succAbove 0).castSucc
  let q0 : Fin 5 := (k.succAbove 1).castSucc
  let r0 : Fin 5 := (k.succAbove 2).castSucc
  have hlt0 : p0 < q0 ∧ q0 < r0 := by
    fin_cases k <;> decide
  have hterm0 : ∀ p q r : Fin 5, (p ≠ p0 ∨ q ≠ q0 ∨ r ≠ r0) →
      (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * zSec hH k hU m * (eps5 ![m, 4, p, q, r] : A)) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (zSec hH k hU r)))
      else 0) = 0 := by
    intro p q r hne
    by_cases hord : p < q ∧ q < r
    · simp only [hord]
      have hbad := fin5_triple_mem_or_eq k p q r hord hne
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, 4, q, r] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 2) (by decide) rfl
        simp [h0]
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, p, 4, r] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 3) (by decide) rfl
        simp [h0]
      · have h0 : ∀ m : Fin 5, eps5 ![m, 4, p, q, 4] = 0 := fun m =>
          eps5_eq_zero_of_eq (a := 1) (b := 4) (by decide) rfl
        simp [h0]
      · simp [hDzk]
      · simp [hDzk]
      · simp [hDzk]
    · simp only [hord, ↓reduceIte]
  rw [Finset.sum_eq_single p0
      (fun p _ hp => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => hterm0 p q r (Or.inl hp))
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single q0
      (fun q _ hq => Finset.sum_eq_zero fun r _ => hterm0 p0 q r (Or.inr (Or.inl hq)))
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single r0
      (fun r _ hr => hterm0 p0 q0 r (Or.inr (Or.inr hr)))
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [hlt0, and_self, ↓reduceIte]
  have hm_eq : ∑ m : Fin 5, (wt5 m : A) * zSec hH k hU m * (eps5 ![m, 4, p0, q0, r0] : A) =
      ((-((-1 : ℤ) ^ k.1) : ℤ) : A) := by
    rw [Finset.sum_eq_single k.castSucc]
    · have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
      rw [hwk, Nat.cast_one, hzk, mul_one, one_mul]
      exact congrArg (Int.cast (R := A)) (eps5_chart4 k)
    · intro m _ hmk
      have hdup := fin5_mem_or_eq k m hmk
      rcases hdup with rfl | rfl | rfl | rfl
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl]; simp
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hm_eq]
  change (((-((-1 : ℤ) ^ k.1) : ℤ) : A)) •
    (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2))) = _
  fin_cases k <;> simp [pow_succ]

private lemma omegaSec_eq_zero_of_eq {i j : Fin 5} (hij : i = j) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    omegaSec hH hP4 i j k hUi hUj = 0 := by
  subst hij; unfold omegaSec; dsimp only; rw [ThetaForm_self, smul_zero]

/-- Cochain-level restriction of `omegaR_cochain` to `U_H^T` along `cov4UH` has ZERO `(2, 1)` part! -/
theorem omegaR_restrict_cov4UH_two_one (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin 4) :
    (pullbackChainMap (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 1 ⟨rfl⟩ α = 0 := by
  let β : Fin 2 → Fin (cov16 hH h6 hSmooth).m := idx4to16 ∘ α
  have hinter : (cov4UH hH h6 hSmooth).inter α ≤
      (UHT hH).ι ⁻¹ᵁ (cov16 hH h6 hSmooth).inter β := fun x hx => by
    rw [Scheme.Hom.mem_preimage]
    exact (mem_opensInter _ _ _).mpr fun m => (mem_opensInter _ _ _).mp hx m
  have hzero : omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ β = 0 :=
    (omegaR_cochain_2_1 hH hP4 h6 hSmooth β).trans
      (omegaSec_eq_zero_of_eq hH hP4 ((idxI_idx4to16 (α 0)).trans (idxI_idx4to16 (α 1)).symm) _ _ _)
  refine (pullbackChainMap_f_apply (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _) 3 2 1 ⟨rfl⟩
      (omegaR_cochain hH hP4 h6 hSmooth) α hinter).trans ?_
  change deRhamMap (secPullback (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl hinter) 2
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ β) = 0
  rw [hzero, map_zero]

end EigenAutSec

end SmoothThreefoldProof

private theorem eigenAutBundle_proof : EigenAutBundle where
  omegaAutTH_pullback_omegaR := @omegaAutTH_pullback_omegaR
  sigmaAutTH_pullback_omegaR := @sigmaAutTH_pullback_omegaR
  omegaSec_four_four := @omegaSec_four_four
  tauSec_four_eq := @tauSec_four_eq
  PhiForm_four_on_chart := @PhiForm_four_on_chart
  omegaR_restrict_cov4UH_two_one := @omegaR_restrict_cov4UH_two_one

end EigenAutProof

end FptCechOmegaLift

theorem solution : FptCechOmegaLift.EigenAutBundle :=
  FptCechOmegaLift.eigenAutBundle_proof
