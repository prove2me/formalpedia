-- Prove2me | Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI
-- name    : HodgeComputerFPT_CechOmegaLiftAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:45:18.599268+00:00
-- url     : https://prove2.me/theorems/9c3fc139-2a04-5b89-97f7-06c6eeb6cbd4
-- title:
--   HodgeComputer definitions: CechOmegaLiftAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLiftAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_4f.hex_22.Def_HodgeComputerFPT_CechOmegaLift_EigenAut
import Theorems.hex_04.hex_e3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_eigen_aut
import Definitions.hex_c2.hex_3e.Def_HodgeComputerFPT_NormContactMap_Threefold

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

theorem omegaAutTH_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    H_dR_pullback (projMap_comp_sTH hH
        (irrelevant_le_map_of_bij hH (φ := omegaAutGraded (H := H) ζ hζ)
          (CyclicGradRing.omegaAut (K := K) (H := H) ζ hζ).bijective)
        (fun a => omegaAutGraded_ofBase (H := H) ζ hζ (MvPolynomial.C a)))
      ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3 (omegaR_class hH hP4 h6 hSmooth) =
    (ζ ^ 2) • omegaR_class hH hP4 h6 hSmooth :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.omegaAutTH_pullback_omegaR
    hH hP4 h6 hSmooth ζ hζ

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
    -(omegaR_class hH hP4 h6 hSmooth) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.sigmaAutTH_pullback_omegaR
    hH hP4 h6 hSmooth hH_even hP4_odd

theorem omegaSec_four_four (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    omegaSec hH hP4 4 4 k hU hU = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.omegaSec_four_four hH hP4 k hU

theorem tauSec_four_eq (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H 4 * Z_hom H k.castSucc)) :
    let hUZ := hU.trans (basicOpen_gk_le_Z hH 4 k)
    let A := Sec (sTH hH) U
    ((9 : A) * (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) H) ^ 2) •
      tauSec hH hP4 4 k hU =
    (MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hUZ j.castSucc) P4 * (zSec hH k hUZ 4) ^ 2) •
      PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K A (zSec hH k hUZ s)) 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.tauSec_four_eq hH hP4 k hU

theorem PhiForm_four_on_chart (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    let A := Sec (sTH hH) U
    let Dz : Fin 4 → KaehlerDifferential K A := fun j =>
      KaehlerDifferential.D K A (zSec hH k hU j.castSucc)
    (PhiForm (zSec hH k hU) (fun s => KaehlerDifferential.D K A (zSec hH k hU s)) 4).1 =
    -((-1 : ℤ) ^ k.1 • (ExteriorAlgebra.ι A (Dz (k.succAbove 0)) *
      ExteriorAlgebra.ι A (Dz (k.succAbove 1)) * ExteriorAlgebra.ι A (Dz (k.succAbove 2)))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.PhiForm_four_on_chart hH k hU

theorem omegaR_restrict_cov4UH_two_one (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin 4) :
    (pullbackChainMap (f := (UHT hH).ι) (sX := (UHT hH).ι ≫ sTH hH) (sY := sTH hH) rfl
      (cov4UH hH h6 hSmooth) (cov16 hH h6 hSmooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 1 ⟨rfl⟩ α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_aut.omegaR_restrict_cov4UH_two_one
    hH hP4 h6 hSmooth α

end EigenvaluesAndRestriction

end SmoothThreefold

end GeneralCY3

section UniversalTK

open FptNormContactMap

private theorem isUnit_six_K : IsUnit (6 : K) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

/-- Smoothness of `FptSymbols.genericH` directly from `FptNormContactMap.genericH_deg65_homog_mem`. -/
theorem genericH_smooth :
    ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j FptSymbols.genericH) := by
  intro k
  refine ⟨65, ?_⟩
  have hk : (Finsupp.single k 65) 0 + (Finsupp.single k 65) 1 +
      (Finsupp.single k 65) 2 + (Finsupp.single k 65) 3 = 65 := by fin_cases k <;> simp
  obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single k 65) hk
  rw [MvPolynomial.X_pow_eq_monomial, hq]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Concrete `σ`-odd degree-4 test polynomial `P₄ = x₀³ x₂ ∈ K[x₀, x₁, x₂, x₃]`. -/
def P4_test : MvPolynomial (Fin 4) K := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2

theorem P4_test_isHomogeneous : P4_test.IsHomogeneous 4 := by
  have h0 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K 0
  have h2 : (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K 2
  simpa [P4_test] using (h0.pow 3).mul h2

theorem P4_test_sigma_odd : CyclicGradRing.sigmaPoly K P4_test = -P4_test := by
  have h0 : CyclicGradRing.sigmaPoly K (MvPolynomial.X (0 : Fin 4)) = MvPolynomial.X 0 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
  have h2 : CyclicGradRing.sigmaPoly K (MvPolynomial.X (2 : Fin 4)) = -MvPolynomial.X 2 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 2) = _; simp
  simp only [P4_test, map_mul, map_pow, h0, h2, mul_neg]

/-- Canonical 16-open smooth affine cover of `T_K`. -/
def cov16_TK : FinAffineCover T_K :=
  cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth

/-- Witness that `T_K` admits a finite affine cover. -/
theorem hTK_cov : Nonempty (FinAffineCover T_K) := ⟨cov16_TK⟩

lemma sTH_genericH_eq_sTK : sTH genericH_isHomogeneous = sTK := by
  unfold sTH sTK
  refine congrArg (Proj.toSpecZero TKGrad ≫ Spec.map ·) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  rfl

/-- Canonical identification morphism `T_K ⟶ THScheme genericH_isHomogeneous`. -/
def idTK_to_TH : T_K ⟶ THScheme genericH_isHomogeneous := 𝟙 T_K

lemma idTK_to_TH_comp : idTK_to_TH ≫ sTH genericH_isHomogeneous = sTK := by
  change 𝟙 T_K ≫ sTH genericH_isHomogeneous = sTK
  rw [Category.id_comp]
  exact sTH_genericH_eq_sTK

/-- `IsSeparated` instance on `THScheme genericH_isHomogeneous` matching `GeneralCY3`. -/
private theorem thSep_genericH : (THScheme genericH_isHomogeneous).IsSeparated :=
  letI := CyclicGradRing.gradedRing genericH_isHomogeneous
  Proj.instIsSeparated (CyclicGradRing.grade K FptSymbols.genericH)

theorem omegaTK_comp_sTK : omegaTK ≫ sTK = sTK := by
  rw [← sTH_genericH_eq_sTK]
  exact projMap_comp_sTH genericH_isHomogeneous _
    (fun _ => by apply CyclicGradRing.ext <;> simp [omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.ofBase])

theorem sigmaTK_comp_sTK : sigmaTK ≫ sTK = sTK := by
  rw [← sTH_genericH_eq_sTK]
  exact projMap_comp_sTH genericH_isHomogeneous _
    (fun a => by
      apply CyclicGradRing.ext
      · exact (CyclicGradRing.sigmaPoly K).commutes a
      · exact map_zero (CyclicGradRing.sigmaPoly K)
      · exact map_zero (CyclicGradRing.sigmaPoly K))

private lemma H_dR_pullback_congr_eq {R : Type} [CommRing R] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

private lemma H_dR_pullback_conj_smul {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g : Y ⟶ Y} {hg : g ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n} {r : R}
    (heig : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g hg hY hY n x = r • x)
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (hcomm : f ≫ ι = ι ≫ g)
    (hX : Nonempty (FinAffineCover X)) :
    @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
      (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) =
      r • @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x := by
  have hse : hYsep₁ = hYsep₂ := Subsingleton.elim _ _
  subst hse
  have h1 := @H_dR_pullback_comp R _ X X Y hXsep hXsep hYsep₁ sX sX sY f ι hf hι hX hX hY n
  have h2 := @H_dR_pullback_comp R _ X Y Y hXsep hYsep₁ hYsep₁ sX sY sY ι g hι hg hX hY hY n
  have h3 := @H_dR_pullback_congr_eq R _ X Y hXsep hYsep₁ sX sY (f ≫ ι) (ι ≫ g) hcomm
    (by rw [Category.assoc, hι, hf]) (by rw [Category.assoc, hg, hι]) hX hY n
  calc @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
        (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x)
      = ((@H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n).comp
          (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n)) x := rfl
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY (f ≫ ι) (by rw [Category.assoc, hι, hf]) hX hY n x :=
          (LinearMap.congr_fun h1 x).symm
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY (ι ≫ g) (by rw [Category.assoc, hg, hι]) hX hY n x :=
          LinearMap.congr_fun h3 x
    _ = ((@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n).comp
          (@H_dR_pullback R _ Y Y hYsep₁ hYsep₁ sY sY g hg hY hY n)) x :=
          LinearMap.congr_fun h2 x
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n
          (@H_dR_pullback R _ Y Y hYsep₁ hYsep₁ sY sY g hg hY hY n x) := rfl
    _ = @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n (r • x) :=
          congrArg (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n) heig
    _ = r • @H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x :=
          map_smul (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n) r x

private lemma H_dR_pullback_conj_neg {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g : Y ⟶ Y} {hg : g ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n}
    (heig : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g hg hY hY n x = -x)
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f : X ⟶ X} (hf : f ≫ sX = sX)
    (hcomm : f ≫ ι = ι ≫ g)
    (hX : Nonempty (FinAffineCover X)) :
    @H_dR_pullback R _ X X hXsep hXsep sX sX f hf hX hX n
      (@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) =
      -(@H_dR_pullback R _ X Y hXsep hYsep₁ sX sY ι hι hX hY n x) := by
  have h1 := H_dR_pullback_conj_smul hXsep hYsep₁ (hYsep₂ := hYsep₂) (r := (-1 : R))
    (by rwa [neg_one_smul]) hι hf hcomm hX
  rwa [neg_one_smul] at h1

private theorem proj_map_congr_TH {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f g : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H} (h : f = g)
    (hf : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map f)
    (hg : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map g) :
    projMapTH hH f hf = projMapTH hH g hg := by
  subst h; rfl

/-- Wrapper around `H_dR_pullback` applied to a cohomology class. -/
def applyPullback {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  @H_dR_pullback R _ X Y hXsep hYsep sX sY f hf hX hY n x

lemma applyPullback_eq {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) :
    applyPullback hXsep hYsep hf hX hY n x =
      @H_dR_pullback R _ X Y hXsep hYsep sX sY f hf hX hY n x := rfl

private lemma exists_conj_pair {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep₁ : Y.IsSeparated) {hYsep₂ hYsep₃ : Y.IsSeparated}
    {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
    {g₁ g₂ : Y ⟶ Y} {hg₁ : g₁ ≫ sY = sY} {hg₂ : g₂ ≫ sY = sY}
    {hY : Nonempty (FinAffineCover Y)} {n : ℤ} {x : H_dR sY hY n} {r : R}
    (heig₁ : @H_dR_pullback R _ Y Y hYsep₂ hYsep₂ sY sY g₁ hg₁ hY hY n x = r • x)
    (heig₂ : @H_dR_pullback R _ Y Y hYsep₃ hYsep₃ sY sY g₂ hg₂ hY hY n x = -x)
    (r' : R) (hr : r = r')
    {ι : X ⟶ Y} (hι : ι ≫ sY = sX)
    {f₁ f₂ : X ⟶ X} (hf₁ : f₁ ≫ sX = sX) (hf₂ : f₂ ≫ sX = sX)
    (hcomm₁ : f₁ ≫ ι = ι ≫ g₁) (hcomm₂ : f₂ ≫ ι = ι ≫ g₂)
    (hX : Nonempty (FinAffineCover X)) :
    ∃ y : H_dR sX hX n,
      y = applyPullback hXsep hYsep₁ hι hX hY n x ∧
      @H_dR_pullback R _ X X hXsep hXsep sX sX f₁ hf₁ hX hX n y = r' • y ∧
      @H_dR_pullback R _ X X hXsep hXsep sX sX f₂ hf₂ hX hX n y = -y := by
  subst hr
  exact ⟨applyPullback hXsep hYsep₁ hι hX hY n x, rfl,
    H_dR_pullback_conj_smul hXsep hYsep₁ heig₁ hι hf₁ hcomm₁ hX,
    H_dR_pullback_conj_neg hXsep hYsep₁ heig₂ hι hf₂ hcomm₂ hX⟩

private theorem exists_omegaR_TK_bundle :
    ∃ y : H_dR sTK hTK_cov 3,
      y = applyPullback (inferInstance : T_K.IsSeparated) thSep_genericH
            idTK_to_TH_comp hTK_cov
            ⟨cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth⟩ 3
            (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) ∧
      H_dR_pullback omegaTK_comp_sTK hTK_cov hTK_cov 3 y = (zeta3K ^ 2) • y ∧
      H_dR_pullback sigmaTK_comp_sTK hTK_cov hTK_cov 3 y = -y := by
  have hb := exists_conj_pair (inferInstance : T_K.IsSeparated) thSep_genericH
    (omegaAutTH_pullback_omegaR genericH_isHomogeneous P4_test_isHomogeneous
      isUnit_six_K genericH_smooth zeta3K zeta3K_cube)
    (sigmaAutTH_pullback_omegaR genericH_isHomogeneous P4_test_isHomogeneous
      isUnit_six_K genericH_smooth genericH_sigma_even P4_test_sigma_odd)
    (zeta3K * zeta3K) (by rw [sq])
    idTK_to_TH_comp omegaTK_comp_sTK sigmaTK_comp_sTK
    (by
      change omegaTK ≫ 𝟙 T_K = 𝟙 T_K ≫ projMapTH genericH_isHomogeneous _ _
      rw [Category.comp_id, Category.id_comp]
      exact (proj_map_congr_TH genericH_isHomogeneous (GradedRingHom.ext fun _ => rfl) _ _).symm)
    (by
      change sigmaTK ≫ 𝟙 T_K = 𝟙 T_K ≫ projMapTH genericH_isHomogeneous _ _
      rw [Category.comp_id, Category.id_comp]
      exact (proj_map_congr_TH genericH_isHomogeneous (GradedRingHom.ext fun _ => rfl) _ _).symm)
    hTK_cov
  rcases hb with ⟨y, h1, h2, h3⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · exact h1
  · rw [sq, h2]
  · rw [h3]

/-- The canonical Carlson–Griffiths cohomology class `omegaR_TK ∈ H³_{dR}(T_K / K)`
built from `P₄ = x₀³ x₂`. -/
def omegaR_TK : H_dR sTK hTK_cov 3 :=
  Classical.choose exists_omegaR_TK_bundle

/-- Exact identification of `omegaR_TK` as the pullback of `omegaR_class` along `idTK_to_TH`. -/
theorem omegaR_TK_eq :
    omegaR_TK = applyPullback (inferInstance : T_K.IsSeparated) thSep_genericH
      idTK_to_TH_comp hTK_cov
      ⟨cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth⟩ 3
      (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) :=
  (Classical.choose_spec exists_omegaR_TK_bundle).1

/-- **`μ₃`-Eigenvalue on `T_K`:** `ω_T^* (omegaR_TK) = ζ₃² • omegaR_TK`! -/
theorem omegaTK_pullback_omegaR_TK :
    H_dR_pullback omegaTK_comp_sTK hTK_cov hTK_cov 3 omegaR_TK =
      (zeta3K ^ 2) • omegaR_TK :=
  (Classical.choose_spec exists_omegaR_TK_bundle).2.1

/-- **`μ₂`-Eigenvalue on `T_K`:** `σ_T^* (omegaR_TK) = -omegaR_TK`! -/
theorem sigmaTK_pullback_omegaR_TK :
    H_dR_pullback sigmaTK_comp_sTK hTK_cov hTK_cov 3 omegaR_TK = -omegaR_TK :=
  (Classical.choose_spec exists_omegaR_TK_bundle).2.2

/-- Cochain-level exact restriction of `omegaR_TK` to `π⁻¹(U_H) = D_+(ofBase H_t)`! -/
theorem omegaR_TK_restrict_UH_two_one (α : Fin 2 → Fin 4) :
    (pullbackChainMap (f := (UHT genericH_isHomogeneous).ι)
      (sX := (UHT genericH_isHomogeneous).ι ≫ sTH genericH_isHomogeneous)
      (sY := sTH genericH_isHomogeneous) rfl
      (cov4UH genericH_isHomogeneous isUnit_six_K genericH_smooth)
      (cov16 genericH_isHomogeneous isUnit_six_K genericH_smooth) idx4to16 (fun _ => le_refl _)).f 3
      (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth) 2 1 ⟨rfl⟩ α = 0 :=
  omegaR_restrict_cov4UH_two_one genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_K genericH_smooth α

end UniversalTK

end FptCechOmegaLift


