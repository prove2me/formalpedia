-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_trFunTK_of_cyclic_pi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:04:27.49139+00:00
-- url     : https://prove2.me/submissions/ec38038c-9307-49ac-82c4-89a1cde612ff

import Definitions.hex_31.hex_65.Def_HodgeComputerFPT_DerivedBridge_Trace
import Definitions.hex_9b.hex_14.Def_HodgeComputerFPT_GysinBindP3_Public

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits HodgeComputer.CechDeRham
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap FptGysinClass FptDerivedBridge

noncomputable section

local instance instGradedRingCycGradPi : GradedRing cycGrad :=
  FptCyclicHomotopy.cyclicGradedRing K FptSymbols.genericH genericH_isHomogeneous

private lemma irrel_cyclicToTK_pi :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant cycGrad).map cyclicToTKGrad := by
  classical
  intro y hy
  have hψ : tkToCyclicGrad y ∈ HomogeneousIdeal.irrelevant cycGrad := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hy ⊢
    have hcomp0 : GradedRing.proj cycGrad 0 (tkToCyclicGrad y) =
        tkToCyclicGrad (GradedRing.proj TKGrad 0 y) := by
      have hsum : tkToCyclicGrad y =
          ∑ d ∈ (DirectSum.decompose TKGrad y).support,
            tkToCyclicGrad (DirectSum.decompose TKGrad y d).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose TKGrad y]
        rw [map_sum]
      rw [hsum, map_sum]
      by_cases h0s : 0 ∈ (DirectSum.decompose TKGrad y).support
      · rw [Finset.sum_eq_single 0]
        · exact DirectSum.decompose_of_mem_same cycGrad
            (tkToCyclicGrad.map_mem (DirectSum.decompose TKGrad y 0).2)
        · intro i _ hi0
          exact DirectSum.decompose_of_mem_ne cycGrad
            (tkToCyclicGrad.map_mem (DirectSum.decompose TKGrad y i).2) hi0
        · intro hnot; exact (hnot h0s).elim
      · have h0z : GradedRing.proj TKGrad 0 y = 0 := by
          change (DirectSum.decompose TKGrad y 0).1 = 0
          rw [DFinsupp.notMem_support_iff.mp h0s]; rfl
        rw [h0z, map_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact DirectSum.decompose_of_mem_ne cycGrad
          (tkToCyclicGrad.map_mem (DirectSum.decompose TKGrad y i).2)
          (fun h => h0s (h ▸ hi))
    rw [hcomp0, hy, map_zero]
  change cyclicToTKGrad (tkToCyclicGrad y) ∈ _
  exact Ideal.mem_map_of_mem cyclicToTKGrad.toRingHom hψ

private lemma tkToCyclic_comp_piTK_aux :
    tkToCyclic ≫ FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous =
      FptNormContactMap.piTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫
      (tkToCyclic ≫ FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ FptNormContactMap.piTK
  have hmap := Proj.awayι_comp_map cyclicToTKGrad irrel_cyclicToTK_pi Nat.zero_lt_one
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i))
    (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
      (FptCyclicHomotopy.mem_P3Grad_X K i))
  rw [← Category.assoc, tkToCyclic]
  change (Proj.awayι TKGrad (cyclicToTKGrad (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i)))
      (cyclicToTKGrad.map_mem (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
        (FptCyclicHomotopy.mem_P3Grad_X K i))) Nat.zero_lt_one ≫
      Proj.map cyclicToTKGrad irrel_cyclicToTK_pi) ≫
      FptCyclicHomotopy.piTK K FptSymbols.genericH genericH_isHomogeneous = _
  rw [hmap, Category.assoc, FptCyclicHomotopy.awayι_comp_piTK K FptSymbols.genericH genericH_isHomogeneous i,
    FptGysinBindP3.awayι_comp_piTK_P3 i, ← Spec.map_comp_assoc]
  congr 1; congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (FptCyclicHomotopy.P3Grad K) (FptCyclicHomotopy.mem_P3Grad_X K i)
  apply HomogeneousLocalization.val_injective
  dsimp only [FptGysinBindP3.ofBaseAwayP3]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  rfl

end

theorem solution
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (x : H_dR FptNormContactMap.sP3 ⟨FptGysinBindP3.p3StdCover⟩ 6) :
    trFunTK_of_cyclic trCyc
        (H_dR_pullback FptNormContactMap.piTK_comp_sP3 ⟨tkCover4⟩ ⟨FptGysinBindP3.p3StdCover⟩ 6 x) =
      trCyc (applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.piTK_comp_sP3 K FptSymbols.genericH genericH_isHomogeneous)
        ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
        ⟨FptCyclicHomotopy.p3StdCover K⟩ 6
        (castH_dR hcK (by simpa using sP3_eq_cyclic_sP3) (Subsingleton.elim _ _) 6 x)) := by
  unfold trFunTK_of_cyclic
  rw [← applyPullbackC_eq FptNormContactMap.piTK_comp_sP3 ⟨tkCover4⟩ ⟨FptGysinBindP3.p3StdCover⟩ 6 x]
  exact trFun_pullbackSwitch_comp_cov (c1 := @Field.toCommRing K _) (c2 := inferInstance) hcK
    (by simpa using sP3_eq_cyclic_sP3)
    (by rw [← tkToCyclic_comp_piTK_aux, ← Category.assoc, cyclicToTK_comp_tkToCyclic, Category.id_comp])
    cyclicToTK_comp_sTK_switch FptNormContactMap.piTK_comp_sP3
    (FptCyclicHomotopy.piTK_comp_sP3 K FptSymbols.genericH genericH_isHomogeneous)
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩
    ⟨FptCyclicHomotopy.p3StdCover K⟩ ⟨FptGysinBindP3.p3StdCover⟩ (Subsingleton.elim _ _) 6 trCyc x
