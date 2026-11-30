-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:44.749308+00:00
-- url     : https://prove2.me/submissions/e14c20eb-a5ca-4e4c-9d8f-55eaf7d1989e

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_2d.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_isCMField_c53b3eefacf8
import Theorems.hex_f7.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_unitaryEquiv_mulVec_b558bbb7cc78
import Theorems.hex_17.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archEmbed_equiv_f5c52b27c4c8
import Theorems.hex_9a.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecAt_equiv_4eae61b5c284
import Theorems.hex_87.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_invApply_equiv_54165e2f43e2
import Theorems.hex_01.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_equiv_f512e222f143
import Theorems.hex_b8.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Majorant_len_equiv_bbfadde09106
import Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsLattice_equiv_9b5710ab838f
import Theorems.hex_16.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_dual_equiv_97ca67004b5e
import Theorems.hex_bb.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsDIntegral_equiv_46a17f8a6739
import Theorems.hex_48.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsIsotropicLine_equiv_39e8cb085546
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latticeStab_equiv_a37fba297502
import Theorems.hex_48.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_archLatticeGroup_equiv_5a3a37cb5603
import Theorems.hex_19.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_lineIndex_equiv_395af7fd725c
import Theorems.hex_86.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_countBelow_equiv_5371bb2f2c5e
import Theorems.hex_01.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_massBelow_equiv_23e1ebf878b3
import Theorems.hex_4e.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e
import Theorems.hex_0b.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_matrixHermSpace_surjective_74c17d99f455

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
universe u w
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
namespace Objects
theorem _root_.solution :
    (∀ (F : Type u) (E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E], IsCMField E) ∧
    (∀ (F : Type u) (E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
      (W : Type w) [AddCommGroup W] [Module E W] (N : ℕ) (h : HermitianForm F E W)
      (v : Basis (Fin N) E W),

      finrank ℚ F = IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E ∧ finrank E W = N ∧

      (∀ x y, (divisionPairOfAdelicFormsFaceColumnsData h v).h (v.equivFun x) (v.equivFun y) = h.toSesq y x) ∧

      unitaryGroupMatrix (conjHom F E) (gram h.toSesq v) =
        IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup (divisionPairOfAdelicFormsFaceColumnsData h v) ∧
      (∀ (g : h.unitaryGroup) (x : W),
        ((unitaryEquiv h v g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v.equivFun x =
          v.equivFun ((g : W ≃ₗ[E] W) x)) ∧

      archUnitary h v = IndefiniteRowSideFullHecke.FiniteCovolume.realPoints (divisionPairOfAdelicFormsFaceColumnsData h v) ∧
      (∀ γ : h.unitaryGroup, realEquiv h v (archEmbed h v γ) =
        IndefiniteRowSideFullHecke.FiniteCovolume.toReal (divisionPairOfAdelicFormsFaceColumnsData h v) (unitaryEquiv h v γ)) ∧
      (∀ x : W, vecAt v x = IndefiniteRowSideFullHecke.FiniteCovolume.realVec (v.equivFun x)) ∧
      (∀ (g : archUnitary h v) (y : InfinitePlace E → Fin N → ℂ),
        invApply g y = IndefiniteRowSideFullHecke.FiniteCovolume.gAct (realEquiv h v g)⁻¹ y) ∧

      Function.Bijective (majOf (h := h) (v := v)) ∧
      (∀ (M : Majorant h v) (y : InfinitePlace E → Fin N → ℂ), M.len y = (majOf M).norm y) ∧

      (∀ L : Submodule (𝓞 E) (Fin N → E),
        FiniteCovolume.IsLattice E (latOf v L) ↔ IndefiniteRowSideFullHecke.FiniteCovolume.IsLattice L) ∧
      (∀ La : AddSubgroup W, FiniteCovolume.IsLattice E La →
        ∃ L : Submodule (𝓞 E) (Fin N → E), latOf v L = La) ∧
      (∀ L : Submodule (𝓞 E) (Fin N → E),
        latOf v (IndefiniteRowSideFullHecke.FiniteCovolume.dual (divisionPairOfAdelicFormsFaceColumnsData h v) L) = dualLattice h (latOf v L)) ∧
      (∀ (D : ℕ) (L : Submodule (𝓞 E) (Fin N → E)), IsDIntegral h D (latOf v L) ↔
        IndefiniteRowSideFullHecke.FiniteCovolume.IsDIntegral (divisionPairOfAdelicFormsFaceColumnsData h v) D L ∧
          L.toAddSubgroup.relIndex (IndefiniteRowSideFullHecke.FiniteCovolume.dual (divisionPairOfAdelicFormsFaceColumnsData h v) L).toAddSubgroup ≠ 0) ∧

      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (γ : h.unitaryGroup),
        γ ∈ latticeStab h (latOf v L) ↔
          unitaryEquiv h v γ ∈ IndefiniteRowSideFullHecke.FiniteCovolume.stab (divisionPairOfAdelicFormsFaceColumnsData h v) L) ∧
      (∀ L : Submodule (𝓞 E) (Fin N → E),
        (archLatticeGroup h v (latOf v L)).map (realEquiv h v).toMonoidHom =
          IndefiniteRowSideFullHecke.FiniteCovolume.gammaInf (divisionPairOfAdelicFormsFaceColumnsData h v) L) ∧

      (∀ l : Submodule E W, FiniteCovolume.IsIsotropicLine h l ↔
        IndefiniteRowSideFullHecke.FiniteCovolume.IsIsotropicLine (divisionPairOfAdelicFormsFaceColumnsData h v)
          (l.map (v.equivFun : W →ₗ[E] (Fin N → E)))) ∧
      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (x : W),
        FiniteCovolume.lineIndex E (latOf v L) x =
          IndefiniteRowSideFullHecke.FiniteCovolume.lineIndex L (v.equivFun x)) ∧

      (∀ (M : Majorant h v) (VV : Set (Fin N → E)) (g : archUnitary h v) (t : ℝ),
        FiniteCovolume.countBelow M (v.equivFun ⁻¹' VV) g t =
          IndefiniteRowSideFullHecke.FiniteCovolume.countBelow (majOf M) VV t (realEquiv h v g)) ∧
      (∀ (M : Majorant h v) (μ : Measure (archUnitary h v)) (FD : Set (archUnitary h v))
        (VV : Set (Fin N → E)) (t : ℝ),
        massBelow M μ FD (v.equivFun ⁻¹' VV) t =
          ∫⁻ g in realMeas h v '' FD, IndefiniteRowSideFullHecke.FiniteCovolume.countBelow (majOf M) VV t g
            ∂(μ.map (realMeas h v))) ∧

      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (x : W),
        (vecStabGroup h v (latOf v L) x).map (realEquiv h v).toMonoidHom =
          IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L (v.equivFun x))) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
      (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N),
      ∃ h : HermitianForm (NumberField.maximalRealSubfield E) E (Fin N → E),
        divisionPairOfAdelicFormsFaceColumnsData h (Pi.basisFun E (Fin N)) = V) := by
  refine ⟨fun F E _ _ _ _ _ _ _ _ => isCMField (F := F),
    fun F E _ _ _ _ _ _ _ _ _ W _ _ N h v => ?_,
    fun E _ _ _ N V => ⟨hermitianFormOfMatrix _ V, matrixHermSpace_surjective V⟩⟩
  exact ⟨fDeg.equiv, by rw [Module.finrank_eq_card_basis v, Fintype.card_fin],
    HermSpace.h.equiv h v, unitaryGroup.equiv h v, unitaryEquiv_mulVec h v, archUnitary.equiv h v,
    archEmbed.equiv h v, vecAt.equiv v, invApply.equiv h v,
    Majorant.equiv, Majorant.len.equiv, (IsLattice.equiv (v := v)).1,
    (IsLattice.equiv (v := v)).2, dual.equiv, IsDIntegral.equiv, latticeStab.equiv,
    archLatticeGroup.equiv, IsIsotropicLine.equiv, lineIndex.equiv, countBelow.equiv,
    massBelow.equiv, vecStabGroup.equiv⟩
end Objects
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
