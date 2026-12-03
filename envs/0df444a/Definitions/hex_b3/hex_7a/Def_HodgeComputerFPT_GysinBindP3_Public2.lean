-- Prove2me | Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2
-- name    : HodgeComputerFPT_GysinBindP3_Public2
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:55:16.047274+00:00
-- url     : https://prove2.me/theorems/b37a9864-433f-575b-b34c-e6b20974545f
-- title:
--   HodgeComputer definitions: GysinBindP3 Public2
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_Public2` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_9b.hex_14.Def_HodgeComputerFPT_GysinBindP3_Public
import Theorems.hex_f6.hex_02.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_public

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

lemma omegaTK_comp_sTK_P3 : omegaTK ≫ sTK = sTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.omegaTK_comp_sTK_P3

lemma gensArtR1_homog (j : Fin 4) : (gensArtR1 j).IsHomogeneous (degsArt4 j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.gensArtR1_homog j

lemma r1OneFormCocycle_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) :
    (r1OneFormCocycle c p q hpq : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.r1OneFormCocycle_eq_zero_of_ne c hpq hne

lemma r1OneFormCocycle_apply_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) (α : Fin (q + 1) → Fin curveU1Cover1.m) :
    r1OneFormCocycle c p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.r1OneFormCocycle_apply_eq_zero_of_ne c hpq hne α

lemma r1OneFormCocycle_closed (c : R1) :
    (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totD 1 (r1OneFormCocycle c) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.r1OneFormCocycle_closed c

/-- Cohomology class `[c • dt] ∈ H¹_{dR}(U₁ / K)`. -/
def r1OneFormClass (c : R1) : H_dR (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ 1 :=
  H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 1
    ((cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH 1 (r1OneFormCocycle c) (r1OneFormCocycle_closed c))

lemma sum_diagExpP3 {N : ℕ} (hN : 1 ≤ N) : ∑ j : Fin 4, diagExpP3 N j = 4 * N - 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.sum_diagExpP3 hN

lemma isUnit_p3Coord_on_inter {k0 ℓ : Fin 4} {W : P3_K.Opens}
    (hk0 : W ≤ p3Open k0) (hℓ : W ≤ p3Open ℓ) :
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.isUnit_p3Coord_on_inter hk0 hℓ

lemma stdEulerCocycle_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) :
    (stdEulerCocycle N e p q hpq : cechObj sP3 p3StdCover.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.stdEulerCocycle_eq_zero_of_ne N e hpq hne

lemma stdEulerCocycle_apply_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) (α : Fin (q + 1) → Fin p3StdCover.m) :
    stdEulerCocycle N e p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.stdEulerCocycle_apply_eq_zero_of_ne N e hpq hne α

theorem stdEulerCocycle_closed {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    (cechDeRhamBicomplex sP3 p3StdCover).totD 6 (stdEulerCocycle N e) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.stdEulerCocycle_closed hN e he

/-- Cohomology class `[stdEulerCocycle N e] ∈ H^6_{dR}(ℙ³_K / K)`. -/
def stdEulerClass {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    H_dR sP3 ⟨p3StdCover⟩ 6 :=
  H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover 6
    ((cechDeRhamComplex sP3 p3StdCover).mkH 6 (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he))

lemma stdEulerCocycle_apply_id_eq {N : ℕ} (e : Fin 4 →₀ ℕ) :
    let hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
      opensInter_le p3StdCover.open_ id 0
    let hu : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ N) :=
      fun j => (isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ id j)).pow N
    stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4) =
      ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ e j) *
        ∏ j : Fin 4, (hu j).unit⁻¹.1) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 0) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_public.stdEulerCocycle_apply_id_eq e _

end FptGysinBindP3


