-- Prove2me | Definitions.hex_f3.hex_16.Def_HodgeComputerFPT_ResidueLaw_P3Trace
-- name    : HodgeComputerFPT_ResidueLaw_P3Trace
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:24:43.218501+00:00
-- url     : https://prove2.me/theorems/f316a3d3-fc3e-5d21-9ef0-adc9cd9005dc
-- title:
--   HodgeComputer definitions: ResidueLaw P3Trace
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_P3Trace` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_f6.hex_c8.Def_HodgeComputerFPT_ResidueLaw_P3Base
import Theorems.hex_ce.hex_7e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_p3_base

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section P3TraceDefs

variable (K : Type u) [Field K] [CharZero K]

lemma p3AwayEquivPoly_symm_dehomog (i : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) K)
    (hP : P ∈ P3Grad K d) :
    (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
      ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_p3_base.{u}.p3AwayEquivPoly_symm_dehomog K i P hP

lemma isLocalization_away_p3XiG (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K e) :
    let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
    letI := f.toRingHom.toAlgebra
    IsLocalization.Away (dehomogPoly K i G) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_p3_base.{u}.isLocalization_away_p3XiG K i G hG

lemma p3StdCover_inter_id_eq :
    (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_p3_base.{u}.p3StdCover_inter_id_eq K

/-- Canonical `K`-algebra isomorphism `ProjSecAway (p3ZeroEquiv K) (x₀ · (x₁ x₂ x₃)) ≃ₐ[K] Laurent3 K`! -/
def p3Away0123EquivLaurent3 :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) ≃ₐ[K] Laurent3 K := by
  let R := MvPolynomial (Fin 3) K
  let f0 : R →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) :=
    (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl).comp (p3AwayEquivPoly K 0).symm.toAlgHom
  letI : Algebra R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := f0.toRingHom.toAlgebra
  letI : Algebra R (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
  have hdehom : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [x123Poly, map_mul,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      dehomogPoly_X_succAbove]
  haveI hloc1 : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := by
    rw [← hdehom]
    exact isLocalization_away_p3XiG K 0 (x123Poly K) (x123Poly_mem K)
  haveI hloc2 : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
      (Laurent3 K) := isLocalization_laurent3 K
  haveI : IsScalarTower K R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) :=
    IsScalarTower.of_algebraMap_eq fun c => (f0.commutes c).symm
  haveI : IsScalarTower K R (Laurent3 K) :=
    IsScalarTower.of_algebraMap_eq fun c => ((polyToLaurent3 K).commutes c).symm
  exact (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R))
    (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) (Laurent3 K)).restrictScalars K

/-- Wrapper for `projBasicOpenSecEquiv` typed with `Sec (sP3 K)` so `.trans (secEquivOfEq (sP3 K) _)`
stays type-correct under `implicit` transparency. -/
def p3BasicEquiv {m : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f ∈ P3Grad K m) (hm : 0 < m) :
    ProjSecAway (p3ZeroEquiv K) f ≃ₐ[K] Sec (sP3 K) (Proj.basicOpen (P3Grad K) f) :=
  projBasicOpenSecEquiv (p3ZeroEquiv K) hf hm

omit [CharZero K] in
lemma p3BasicEquiv_res {m n : ℕ} {f g x : MvPolynomial (Fin 4) K}
    (hf : f ∈ P3Grad K m) (hm : 0 < m) (hg : g ∈ P3Grad K n) (hx : x = f * g)
    (hle : Proj.basicOpen (P3Grad K) x ≤ Proj.basicOpen (P3Grad K) f)
    (z : ProjSecAway (p3ZeroEquiv K) f) :
    secRes (sP3 K) hle (p3BasicEquiv K hf hm z) =
      p3BasicEquiv K (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)
        (projAwayMapAlg (p3ZeroEquiv K) hg hx z) :=
  projBasicOpenSecEquiv_res (p3ZeroEquiv K) hf hm hg hx hle z

/-- Canonical `K`-algebra isomorphism `Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) ≃ₐ[K] Laurent3 K`! -/
def p3Open0123EquivLaurent3 :
    Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) ≃ₐ[K] Laurent3 K :=
  ((secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)).trans
    (p3BasicEquiv K (x0123Poly_mem K) (by omega)).symm).trans
    (p3Away0123EquivLaurent3 K)

/-- Raw residue functional on Čech–de Rham 6-cochains of `ℙ³` over `p3StdCover K`. -/
def resP3Raw : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 6 →ₗ[K] K where
  toFun c := laurent3Residue K
    (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c 3 3 ⟨rfl⟩ (p3Id4 K)))
  map_add' c₁ c₂ := by
    change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c₁ 3 3 ⟨rfl⟩ (p3Id4 K) + c₂ 3 3 ⟨rfl⟩ (p3Id4 K))) = _
    rw [map_add, map_add]
  map_smul' r c := by
    change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (r • c 3 3 ⟨rfl⟩ (p3Id4 K))) = _
    rw [map_smul, map_smul]; rfl

/-- Left inverse `Localization.Away (X_i * G) →ₐ[K] ProjSecAway (p3ZeroEquiv K) (X_i * G)`
evaluating `x_i ↦ 1`, `x_{i.succAbove k} ↦ x_{i.succAbove k} / x_i`! -/
def locAwayXiGToProjSec (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    Localization.Away (MvPolynomial.X i * G) →ₐ[K]
      ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) := by
  let gAlg : MvPolynomial (Fin 4) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hu : IsUnit (gAlg (MvPolynomial.X i * G)) := by
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by
      simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg G) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      let := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i G hG
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (dehomogPoly K i G)
    rw [hXi, one_mul]; exact hGu
  exact
    { toRingHom := IsLocalization.Away.lift (MvPolynomial.X i * G) hu
      commutes' := fun c => by
        change IsLocalization.Away.lift (MvPolynomial.X i * G) hu
          (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact gAlg.commutes c }

end P3TraceDefs

/-- Bundled evaluation lemmas for `p3Away0123EquivLaurent3` and `p3Open0123EquivLaurent3`. -/
structure ResidueLawResP3AProp : Prop where
  p3Away0123EquivLaurent3_mk : ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 4)),
    p3Away0123EquivLaurent3 K (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1
  p3Open0123EquivLaurent3_apply_mk : ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 4)),
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (projBasicOpenSecEquiv (p3ZeroEquiv K) (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1

/-- Bundled coboundary-vanishing theorem `resP3Raw_totD_eq_zero` on `ℙ³`. -/
structure ResidueLawResP3BProp : Prop where
  resP3Raw_totD_eq_zero : ∀ (K : Type u) [Field K] [CharZero K]
    (b : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 5),
    resP3Raw K ((cechDeRhamComplex (sP3 K) (p3StdCover K)).dEq (show (5 : ℤ) + 1 = 6 from rfl) b) = 0

end FptResidueLaw


