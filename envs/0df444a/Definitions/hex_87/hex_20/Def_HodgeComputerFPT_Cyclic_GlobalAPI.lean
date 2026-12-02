-- Prove2me | Definitions.hex_87.hex_20.Def_HodgeComputerFPT_Cyclic_GlobalAPI
-- name    : HodgeComputerFPT_Cyclic_GlobalAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:33.032737+00:00
-- url     : https://prove2.me/theorems/8720b283-a163-5881-aca2-b5abbbd8ed64
-- title:
--   HodgeComputer definitions: Cyclic GlobalAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_GlobalAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_8a.hex_df.Def_HodgeComputerFPT_Cyclic_Global
import Theorems.hex_de.hex_cd.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_pi_scheme
import Theorems.hex_83.hex_80.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_univ_chart

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

section PiChartAPI

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

lemma piTK_comp_sP3 : piTK K H hH ≫ sP3 K = sT K H hH :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.piTK_comp_sP3 K H hH

lemma omegaTK_comp_piTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ piTK K H hH = piTK K H hH :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.omegaTK_comp_piTK K H hH ζ hζ

lemma omegaTK_comp_sT (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ sT K H hH = sT K H hH :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.omegaTK_comp_sT K H hH ζ hζ

lemma sigmaTK_comp_piTK (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ piTK K H hH = piTK K H hH ≫ sigmaP3 K :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.sigmaTK_comp_piTK K H hH hσH

lemma sigmaTK_comp_sT (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sT K H hH = sT K H hH :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.sigmaTK_comp_sT K H hH hσH

lemma piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.piTK_preimage_basicOpen K H hH hd F hF

lemma isAffineOpen_piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K)
    (hF : F ∈ P3Grad K d) :
    IsAffineOpen (piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.isAffineOpen_piTK_preimage_basicOpen K H hH hd F hF

lemma projBasicOpenSecEquiv_piTK {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d)
    (z : ProjSecAway (p3ZeroEquiv K) F) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    secPullback (piTK_comp_sP3 K H hH) (le_of_eq (piTK_preimage_basicOpen K H hH hd F hF).symm)
        (projBasicOpenSecEquiv (p3ZeroEquiv K) hF hd z) =
      projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hF) hd
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
          (ofBaseGraded_zeroEquiv K H) F z) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.projBasicOpenSecEquiv_piTK K H hH hd F hF (piTK_comp_sP3 K H hH)
    (piTK_preimage_basicOpen K H hH hd F hF) z

/-- Universal `CubicExt` chart isomorphism on `D_+(x_i · G)`. -/
def tkAwayXiGEquivCubicExt (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG) ≃ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  AlgEquiv.ofBijective (tkAwayXiGMap K H hH i G hG) (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart.{u}.tkAwayXiGMap_bijective K H hH i G hG)

lemma tkAwayXiGEquivCubicExt_ofBase (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.ofBase (K := K) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart.{u}.tkAwayXiGMap_ofBase K H hH i G hG a

lemma tkAwayXiGEquivCubicExt_deckAut (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
        (tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ)
        (ofBaseGraded K H (MvPolynomial.X i * G))
        (tkAwayXiGEquivCubicExt K H hH i G hG x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart.{u}.tkAwayXiGMap_deckAut K H hH i G hG ζ hζ x

lemma tkAwayXiGEquivCubicExt_awayMap_H (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (tkAwayXiGEquivCubicExt K H hH i G hG x) =
      tkAwayXiGEquivCubicExt K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH))
        (CubicExt.cast
          (CubicExt.map (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH)
            (mul_assoc (MvPolynomial.X i) G H).symm) x)
          (by
            apply HomogeneousLocalization.val_injective
            dsimp only [hInAway]
            rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [OneMemClass.coe_one, one_mul]
            ring)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart.{u}.tkAwayXiGMap_awayMap_H K H hH i G hG x

theorem isLocalization_away_hInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
    IsLocalization.Away (hInAway K H hH i G hG)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart.{u}.isLocalization_away_hInAway K H hH i G hG

end PiChartAPI

section GlobalOpenAPI

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

abbrev smoothCover16T (hS : SmoothSextic K H) : FinAffineCover (CyclicThreefold K H hS.isHomog) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  { m := 16,
    open_ := fun a => Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)),
    isAffine := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16T_isAffine hS,
    covers := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16T_covers hS }

lemma openTH_eq_basicOpen (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    openTH hH = Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
  piTK_preimage_basicOpen K H hH (by omega) H hH

lemma isAffineOpen_openTH (hH : H.IsHomogeneous 6) : IsAffineOpen (openTH hH) :=
  isAffineOpen_piTK_preimage_basicOpen K H hH (by omega) H hH

instance isAffine_openTH (hH : H.IsHomogeneous 6) : IsAffine (openTH hH).toScheme :=
  isAffineOpen_openTH hH

abbrev smoothCover16TH (hS : SmoothSextic K H) : FinAffineCover (openTH hS.isHomog).toScheme :=
  { m := 16,
    open_ := fun a => (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a,
    isAffine := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16TH_isAffine hS,
    covers := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16TH_covers hS }

lemma w16InterTail_mem (hH : H.IsHomogeneous 6) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    w16InterTail H α ∈ P3Grad K (w16InterTailDeg α) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.w16InterTail_mem hH α

lemma smoothCover16_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16 hS).inter α =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16_inter_eq hS α

lemma smoothCover16T_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (smoothCover16T hS).inter α =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme.{u}.smoothCover16T_inter_eq hS α

omit [CharZero K] in
lemma kChainMap_isQuasiIso_of_bijective {C D : KComplex.{u, u} K}
    (φ : KChainMap C D) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (φ.f n) (hbij n)
  let ψ : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => (e (n + 1)).injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 : (e (n + 1)) (C.d n ((e n).symm y)) = D.d n ((e n) ((e n).symm y)) :=
          (LinearMap.congr_fun (φ.comm n) ((e n).symm y)).symm
        rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) }
  have hba : ψ.comp φ = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  have hab : φ.comp ψ = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨ψ.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (ψ.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

section OpenTHEndos

variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Deck automorphism `ω_{TH}` restricted to the affine open `π⁻¹ U_H`. -/
def omegaTH : (openTH hS.isHomog).toScheme ⟶ (openTH hS.isHomog).toScheme :=
  (omegaTK K H hS.isHomog ζ hζ).resLE (openTH hS.isHomog) (openTH hS.isHomog) (by
    let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])

lemma omegaTH_comp_ι :
    omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι = (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ := by
  simp [omegaTH]

lemma omegaTH_comp_sTH :
    omegaTH hS ζ hζ ≫ sTH hS.isHomog = sTH hS.isHomog := by
  rw [sTH, ← Category.assoc, omegaTH_comp_ι, Category.assoc, omegaTK_comp_sT]

lemma omegaTH_pow_three :
    omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ = 𝟙 (openTH hS.isHomog).toScheme := by
  apply (cancel_mono (openTH hS.isHomog).ι).mp
  calc
    (omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ) ≫ (openTH hS.isHomog).ι
        = omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [Category.assoc, Category.assoc, omegaTH_comp_ι]
    _ = omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [← Category.assoc (omegaTH hS ζ hζ) (openTH hS.isHomog).ι, omegaTH_comp_ι, Category.assoc]
    _ = (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [← Category.assoc (omegaTH hS ζ hζ) (openTH hS.isHomog).ι, omegaTH_comp_ι, Category.assoc]
    _ = 𝟙 (openTH hS.isHomog).toScheme ≫ (openTH hS.isHomog).ι := by
            rw [omegaTK_pow_three, Category.comp_id, Category.id_comp]

/-- Involution `σ_{TH}` restricted to `π⁻¹ U_H` when `σ(H) = H`. -/
def sigmaTH (hσH : sigmaP3Poly K H = H) :
    (openTH hS.isHomog).toScheme ⟶ (openTH hS.isHomog).toScheme :=
  (sigmaTK K H hS.isHomog hσH).resLE (openTH hS.isHomog) (openTH hS.isHomog) (by
    let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen]
    have hfix : sigmaGraded K H hσH (ofBaseGraded K H H) = ofBaseGraded K H H := by
      apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH]
    rw [hfix])

lemma sigmaTH_comp_ι (hσH : sigmaP3Poly K H = H) :
    sigmaTH hS hσH ≫ (openTH hS.isHomog).ι = (openTH hS.isHomog).ι ≫ sigmaTK K H hS.isHomog hσH := by
  simp [sigmaTH]

lemma sigmaTH_comp_sTH (hσH : sigmaP3Poly K H = H) :
    sigmaTH hS hσH ≫ sTH hS.isHomog = sTH hS.isHomog := by
  rw [sTH, ← Category.assoc, sigmaTH_comp_ι, Category.assoc, sigmaTK_comp_sT]

/-- `K`-algebra automorphism `ω_{openTH}` on `Sec (sT K H hS.isHomog) (openTH hS.isHomog)`. -/
def omegaOpenTHAlg :
    Sec (sT K H hS.isHomog) (openTH hS.isHomog) →ₐ[K] Sec (sT K H hS.isHomog) (openTH hS.isHomog) :=
  secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (by
    let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])

/-- `K`-algebra automorphism `σ_{openTH}` on `Sec (sT K H hS.isHomog) (openTH hS.isHomog)`. -/
def sigmaOpenTHAlg (hσH : sigmaP3Poly K H = H) :
    Sec (sT K H hS.isHomog) (openTH hS.isHomog) →ₐ[K] Sec (sT K H hS.isHomog) (openTH hS.isHomog) :=
  secPullback (sigmaTK_comp_sT K H hS.isHomog hσH) (by
    let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen]
    have hfix : sigmaGraded K H hσH (ofBaseGraded K H H) = ofBaseGraded K H H := by
      apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH]
    rw [hfix])

/-- Named `Nonempty` cover witness for `openTH`. -/
theorem openTHHasFinAffineCover (hH : H.IsHomogeneous 6) :
    Nonempty (FinAffineCover (openTH hH).toScheme) :=
  ⟨FinAffineCover.ofAffine (openTH hH).toScheme⟩

/-- The `ζ`-eigenspace of `H^n_{dR}(T/K)` under `ω_T^*`. -/
abbrev H_dR_cyclic_zeta (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) :=
  LinearMap.ker
    (H_dR_pullback (omegaTK_comp_sT K H hH ζ hζ)
      (tkHasFinAffineCover K H hH) (tkHasFinAffineCover K H hH) n - ζ • LinearMap.id)

/-- Canonical `K`-algebra isomorphism `Sec (sT K H hH) (openTH hH) ≃ₐ[K] Sec (sTH hH) ⊤`. -/
def openTHSecTopEquiv (hH : H.IsHomogeneous 6) :
    Sec (sT K H hH) (openTH hH) ≃ₐ[K] Sec (sTH hH) ⊤ :=
  secEquivOfOpenImmersion (sT K H hH) (openTH hH) ⊤ (openTH hH) (by
    rw [← Scheme.Opens.ι_preimage_self (openTH hH), Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_idem])

omit [CharZero K] in
private lemma algEquiv_deRhamComplexMap_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (deRhamComplexMap e.toAlgHom).IsQuasiIso :=
  kChainMap_isQuasiIso_of_bijective (deRhamComplexMap e.toAlgHom) fun n => by
    cases n with
    | negSucc _ =>
      exact ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun z => ⟨PUnit.unit, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
    | ofNat p =>
      refine ⟨fun x y hxy => ?_, fun y => ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩⟩
      · let x' : deRhamModule K A p := x
        let y' : deRhamModule K A p := y
        have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext a; exact e.symm_apply_apply a
        have hx : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p x') = x' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        have hy : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p y') = y' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        exact hx.symm.trans ((congrArg (deRhamMap e.symm.toAlgHom p) hxy).trans hy)
      · let y' : deRhamModule K B p := y
        have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by ext a; exact e.apply_symm_apply a
        change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p y') = y'
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]

/-- Canonical `K`-linear isomorphism `H^n(Ω•(openTH)) ≃ₗ[K] H^n_{dR}(openTH)` via `cechDeRhamAug`! -/
def openTH_H_dR_equiv (hS : SmoothSextic K H) (n : ℤ) :
    (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n ≃ₗ[K]
      H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n :=
  (((algEquiv_deRhamComplexMap_isQuasiIso (openTHSecTopEquiv hS.isHomog)).equiv n).trans
    ((cechDeRhamAug_isQuasiIso (sTH hS.isHomog) (smoothCover16TH hS)).equiv n)).trans
    (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog)
      (smoothCover16TH hS) n)

/-- Specification of the global trace family `Tr_π : H^n_dR(T/K) →ₗ[K] H^n_dR(ℙ³/K)`. -/
structure IsTrPiFamily
    (f : ∀ n : ℤ, H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n →ₗ[K]
      H_dR (sP3 K) ⟨p3StdCover K⟩ n) : Prop where
  comp_pullback : ∀ n : ℤ,
    (f n).comp (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) = LinearMap.id
  comp_omega : ∀ (n : ℤ) (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n),
    f n (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) = f n x
  comp_sigma : ∀ (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n),
    f n (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) =
      H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ n (f n x)

structure IsOpenRestrictionEquiv (n : ℤ)
    (e : H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K]
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).H n) : Prop where
  comp_eq : ∀ x : H_dR_cyclic_zeta hS.isHomog ζ hζ n, openTH_H_dR_equiv hS n
    ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n (e x)) =
    H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
      (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

end OpenTHEndos

end GlobalOpenAPI

/-- Existence of the global algebraic trace `Tr_π`. -/
structure CyclicGlobalTraceProp : Prop where
  exists_trPi : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    ∃ f, IsTrPiFamily hS ζ hζ f

/-- Existence and `σ`-equivariance of the global cyclic `ζ`-eigenspace quasi-isomorphism. -/
structure CyclicGlobalQIProp : Prop where
  exists_H_dR_cyclic_zeta_equiv_open : ∀ {K : Type u} [Field K] [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ),
    ∃ e, IsOpenRestrictionEquiv hS ζ hζ n e
  openTH_H_dR_equiv_sigma : ∀ {K : Type u} [Field K] [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hS : SmoothSextic K H) (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (v : (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n),
    H_dR_pullback (sigmaTH_comp_sTH hS hσH) (openTHHasFinAffineCover hS.isHomog)
      (openTHHasFinAffineCover hS.isHomog) n (openTH_H_dR_equiv hS n v) =
    openTH_H_dR_equiv hS n ((deRhamComplexMap (sigmaOpenTHAlg hS hσH)).mapH n v)
  mem_H_dR_eigen_of_comm : ∀ {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω σ : X ⟶ X} (hωs : ω ≫ sX = sX) (hσs : σ ≫ sX = sX),
    ω ≫ σ = σ ≫ ω → ∀ (μ : K) (n : ℤ) {v : H_dR sX hX n},
    v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id) →
    H_dR_pullback hσs hX hX n v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id)
  H_dR_pullback_comm_sq : ∀ {K : Type u} [Field K] [CharZero K]
    {X Y Z W : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
    {f1 : X ⟶ Y} {g1 : Y ⟶ W} {f2 : X ⟶ Z} {g2 : Z ⟶ W}
    (hf1 : f1 ≫ sY = sX) (hg1 : g1 ≫ sW = sY) (hf2 : f2 ≫ sZ = sX) (hg2 : g2 ≫ sW = sZ),
    f1 ≫ g1 = f2 ≫ g2 →
    ∀ (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
      (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W))
      (n : ℤ) (v : H_dR sW hW n),
    H_dR_pullback hf1 hX hY n (H_dR_pullback hg1 hY hW n v) =
      H_dR_pullback hf2 hX hZ n (H_dR_pullback hg2 hZ hW n v)

end FptCyclicHomotopy


