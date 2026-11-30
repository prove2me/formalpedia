-- Prove2me | Definitions.hex_c0.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LineChartPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LineChartPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:00.907103+00:00
-- url     : https://prove2.me/theorems/c08618aa-2365-55db-a686-394f0abcff41
-- title:
--   Line Chart Pf
-- statement:
--   Definitions and structural lemmas for Line Chart Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineChartPf.lean

import Definitions.hex_10.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
namespace LateralTheory.E.LineChartPf
attribute [local instance] MvPolynomial.gradedAlgebra
def eU : {j : Fin 2 // j ≠ 0} ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨1, by decide⟩
  left_inv := by
    rintro ⟨j, hj⟩
    apply Subtype.ext
    fin_cases j
    · exact absurd rfl hj
    · rfl
  right_inv := by intro; rfl
def awayEquiv : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≃+* Polynomial ℤ :=
  (GlobalTheory.ProjSpace.polyEquivAway ℤ 1 0).symm.trans
    ((MvPolynomial.renameEquiv ℤ eU).trans (MvPolynomial.uniqueAlgEquiv ℤ PUnit.{1})).toRingEquiv
def projectiveLineAffineChartOverIntegers : Spec (CommRingCat.of (Polynomial ℤ)) ⟶ P1 :=
  Spec.map awayEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X ℤ 0) one_pos
instance : IsOpenImmersion projectiveLineAffineChartOverIntegers := by
  unfold projectiveLineAffineChartOverIntegers
  haveI : IsIso (Spec.map awayEquiv.toCommRingCatIso.hom) := inferInstance
  haveI : IsOpenImmersion (Spec.map awayEquiv.toCommRingCatIso.hom) := IsOpenImmersion.of_isIso _
  exact IsOpenImmersion.comp (Spec.map awayEquiv.toCommRingCatIso.hom) (Proj.awayι _ _ _ _)
def zIso : Spec (CommRingCat.of ℤ) ≅ ⊤_ Scheme := specZIsTerminal.uniqueUpToIso terminalIsTerminal
end LateralTheory.E.LineChartPf


