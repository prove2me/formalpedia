-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:28:54.163485+00:00
-- url     : https://prove2.me/submissions/68274959-113f-4f71-9888-16045d6e9a1c

import Definitions.hex_f3.hex_16.Def_HodgeComputerFPT_ResidueLaw_P3Trace
import Theorems.hex_33.hex_80.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_resP3_faces
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section ResP3BProofs

variable (K : Type u) [Field K] [CharZero K]

private lemma resP3Raw_face_zero (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_faces.{u}.resP3Raw_face_zero K k ω

omit [CharZero K] in
private lemma tot_dEq_five_six (B : KBicomplex.{u, u} K) (b : B.tot.obj 5) :
    B.tot.dEq (show (5 : ℤ) + 1 = 6 from rfl) b = B.totD 5 b :=
  rfl

/-- `resP3Raw` vanishes identically on all Čech–de Rham 6-coboundaries `totD 5 b`! -/
lemma resP3Raw_totD_eq_zero (b : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 5) :
    resP3Raw K ((cechDeRhamComplex (sP3 K) (p3StdCover K)).dEq (show (5 : ℤ) + 1 = 6 from rfl) b) = 0 := by
  have hdeq : (cechDeRhamComplex (sP3 K) (p3StdCover K)).dEq (show (5 : ℤ) + 1 = 6 from rfl) b =
      (cechDeRhamBicomplex (sP3 K) (p3StdCover K)).totD 5 b :=
    tot_dEq_five_six K (cechDeRhamBicomplex (sP3 K) (p3StdCover K)) b
  rw [hdeq]
  change laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        ((cechDeRhamBicomplex (sP3 K) (p3StdCover K)).totD 5 b 3 3 ⟨rfl⟩
          (p3Id4 K))) = 0
  rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex (sP3 K) (p3StdCover K)) 5 2 2 ⟨rfl⟩ b]
  let η : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) 2 := b 2 3 ⟨rfl⟩ (p3Id4 K)
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamDiff K _ 2 η +
        (-1 : ℤ) ^ 3 • ∑ k : Fin 4, (-1 : ℤ) ^ k.1 •
          deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
            (b 3 2 ⟨rfl⟩ (p3Id4 K ∘ k.succAbove)))) = 0
  rw [map_add, map_add, map_zsmul, map_zsmul, map_sum, map_sum]
  have h1 : laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamDiff K _ 2 η)) = 0 := by
    rw [deRhamMap_diff]
    exact laurent3Residue_diff_eq_zero K _
  have h2 : ∑ k : Fin 4, laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K)
        (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
        (b 3 2 ⟨rfl⟩ (p3Id4 K ∘ k.succAbove)))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_zsmul, map_zsmul, resP3Raw_face_zero K k, smul_zero]
  rw [h1, h2, smul_zero, add_zero]

end ResP3BProofs

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.ResidueLawResP3BProp.{u} where
  resP3Raw_totD_eq_zero := @FptResidueLaw.resP3Raw_totD_eq_zero.{u}
