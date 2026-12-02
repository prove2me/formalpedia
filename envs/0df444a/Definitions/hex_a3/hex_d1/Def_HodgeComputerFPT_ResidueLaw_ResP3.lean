-- Prove2me | Definitions.hex_a3.hex_d1.Def_HodgeComputerFPT_ResidueLaw_ResP3
-- name    : HodgeComputerFPT_ResidueLaw_ResP3
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:31:50.050286+00:00
-- url     : https://prove2.me/theorems/a3d12881-8e2c-518b-b4e7-19c67b1230ff
-- title:
--   HodgeComputer definitions: ResidueLaw ResP3
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_ResP3` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_f3.hex_16.Def_HodgeComputerFPT_ResidueLaw_P3Trace
import Theorems.hex_ab.hex_c6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_resP3_a
import Theorems.hex_03.hex_ec.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_resP3_b

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section ResP3Defs

variable (K : Type u) [Field K] [CharZero K]

lemma p3Open0123EquivLaurent3_apply_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (projBasicOpenSecEquiv (p3ZeroEquiv K) (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_a.{u}.p3Open0123EquivLaurent3_apply_mk K n a ha

lemma resP3Raw_totD_eq_zero (b : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 5) :
    resP3Raw K ((cechDeRhamComplex (sP3 K) (p3StdCover K)).dEq (show (5 : ℤ) + 1 = 6 from rfl) b) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_b.{u}.resP3Raw_totD_eq_zero K b

omit [CharZero K] in
private def liftHOfRaw (C : KComplex.{u, u} K) (m n : ℤ) (hmn : m + 1 = n)
    (f : C.obj n →ₗ[K] K) (hf : ∀ b, f (C.dEq hmn b) = 0) :
    C.H n →ₗ[K] K := by
  subst hmn
  exact Submodule.liftQ (C.boundariesInCycles (m + 1)) (f.comp (C.cycles (m + 1)).subtype) (by
    rintro ⟨c, hc⟩ hb
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    obtain ⟨b, hb_eq⟩ := (KComplex.mem_boundaries_succ_iff C m c).mp hb
    change f c = 0
    rw [← hb_eq]
    exact hf b)

omit [CharZero K] in
private lemma liftHOfRaw_mkH (C : KComplex.{u, u} K) (m n : ℤ) (hmn : m + 1 = n)
    (f : C.obj n →ₗ[K] K) (hf : ∀ b, f (C.dEq hmn b) = 0)
    (c : C.obj n) (hc : C.d n c = 0) :
    liftHOfRaw K C m n hmn f hf (C.mkH n c hc) = f c := by
  subst hmn
  rfl

/-- **Algebraic Top-Degree Residue `resP3 : H^6_{dR}(ℙ³/K) →ₗ[K] K`**! -/
def resP3 : H_dR (sP3 K) ⟨p3StdCover K⟩ 6 →ₗ[K] K :=
  (liftHOfRaw K (cechDeRhamComplex (sP3 K) (p3StdCover K)) 5 6 (show (5 : ℤ) + 1 = 6 from rfl)
    (resP3Raw K) (resP3Raw_totD_eq_zero K)).comp
    (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6).symm.toLinearMap

lemma resP3_mkH (c : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 6)
    (hc : (cechDeRhamComplex (sP3 K) (p3StdCover K)).d 6 c = 0) :
    resP3 K (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
      ((cechDeRhamComplex (sP3 K) (p3StdCover K)).mkH 6 c hc)) =
      resP3Raw K c := by
  simp only [resP3, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact liftHOfRaw_mkH K (cechDeRhamComplex (sP3 K) (p3StdCover K)) 5 6 (show (5 : ℤ) + 1 = 6 from rfl)
    (resP3Raw K) (resP3Raw_totD_eq_zero K) c hc

end ResP3Defs

/-- Bundled `resP3_sigma` and `projSecToLocAway` split-injectivity theorems. -/
structure ResidueLawSigmaLocProp : Prop where
  resP3_sigma : ∀ (K : Type u) [Field K] [CharZero K] (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6),
    resP3 K (H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x
  deRhamMap_projSecToLocAway_XiG_injective : ∀ (K : Type u) [Field K] [CharZero K] (i : Fin 4)
    {e : ℕ} (G : MvPolynomial (Fin 4) K) (_hG : G ∈ P3Grad K e) (p : ℕ),
    Function.Injective (deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) p)

end FptResidueLaw


