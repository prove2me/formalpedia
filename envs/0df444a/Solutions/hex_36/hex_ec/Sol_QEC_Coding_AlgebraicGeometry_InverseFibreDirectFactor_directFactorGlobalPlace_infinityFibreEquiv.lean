-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.directFactorGlobalPlace_infinityFibreEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T18:47:20.137005+00:00
-- url     : https://prove2.me/submissions/7b537b8e-62cf-4d94-a6d8-a2f4fd507010

import Definitions.hex_72.hex_24.Def_QEC_Coding_AlgebraicGeometry_Residues_Direct_IntegralDifferentialResidue
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_d8.hex_94.Def_QEC_Coding_AlgebraicGeometry_Residues_Inverse_FibreDirectFactor
import Theorems.hex_09.hex_9b.Thm_QEC_Coding_AlgebraicGeometry_InverseFibreDirectFactor_directFactorPlace_infinityFibreEquiv

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor
open scoped Polynomial RatFunc
open UniqueFactorizationMonoid
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [oldPolynomialAlgebra : Algebra k[X] F]
variable [oldRationalAlgebra : Algebra k⟮X⟯ F]
variable [oldScalarTower : IsScalarTower k[X] k⟮X⟯ F]
variable [oldFunctionField : _root_.FunctionField k F]
variable [oldSeparable : Algebra.IsSeparable k⟮X⟯ F]
local notation3 "inverseRationalAlgebra" =>
  InverseAffinePlace.transportedRationalAlgebra
    (oldRationalAlgebra := oldRationalAlgebra) k F
local notation3 "inversePolynomialAlgebra" =>
  InverseAffinePlace.transportedPolynomialAlgebra
    (oldRationalAlgebra := oldRationalAlgebra) k F
local notation3 "inverseScalarTower" =>
  InverseAffinePlace.transportedScalarTower
    (oldRationalAlgebra := oldRationalAlgebra) k F
local notation3 "inverseFunctionField" =>
  InverseAffinePlace.transportedFunctionField
    (oldRationalAlgebra := oldRationalAlgebra)
    (oldFunctionField := oldFunctionField) k F
local notation3 "inverseIsSeparable" =>
  InverseAffinePlace.transportedIsSeparable
    (oldRationalAlgebra := oldRationalAlgebra)
    (oldSeparable := oldSeparable) k F
omit oldPolynomialAlgebra oldScalarTower
namespace QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor
theorem _root_.solution
    (D : InverseAffinePlace.infinityFibre
      (oldRationalAlgebra := oldRationalAlgebra) k F) :
    letI : Algebra k⟮X⟯ F := inverseRationalAlgebra
    letI : Algebra k[X] F := inversePolynomialAlgebra
    letI : IsScalarTower k[X] k⟮X⟯ F := inverseScalarTower
    letI : _root_.FunctionField k F := inverseFunctionField
    letI : Algebra.IsSeparable k⟮X⟯ F := inverseIsSeparable
    AffinePlace.globalPlace k F
        (DirectIntegralDifferentialResidue.directFactorPlace k F
          (Polynomial.idealX k)
          (infinityFibreEquivDirectFactors
            (oldRationalAlgebra := oldRationalAlgebra) k F D)) =
      InverseAffinePlace.globalPlace
        (oldRationalAlgebra := oldRationalAlgebra) k F D := by
  letI : Algebra k⟮X⟯ F := inverseRationalAlgebra
  letI : Algebra k[X] F := inversePolynomialAlgebra
  letI : IsScalarTower k[X] k⟮X⟯ F := inverseScalarTower
  letI : _root_.FunctionField k F := inverseFunctionField
  letI : Algebra.IsSeparable k⟮X⟯ F := inverseIsSeparable
  rw [directFactorPlace_infinityFibreEquiv
    (oldRationalAlgebra := oldRationalAlgebra)
    (oldFunctionField := oldFunctionField)
    (oldSeparable := oldSeparable)]
  rfl
end QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor
