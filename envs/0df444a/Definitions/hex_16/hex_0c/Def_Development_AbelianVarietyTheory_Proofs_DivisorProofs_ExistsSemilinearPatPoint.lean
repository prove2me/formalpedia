-- Prove2me | Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T18:53:41.663548+00:00
-- url     : https://prove2.me/theorems/160cb2a6-db2c-5e89-bb7a-66925f186970
-- title:
--   Exists Semilinear Pat Point
-- statement:
--   Definitions and structural lemmas for Exists Semilinear Pat Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearPatPoint.lean

import Mathlib
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLattices
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegEigLatEqOfIso
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_3b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOfLeOfISupIndep
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LieIndex
section Lie
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] [IsCommMonObj G]
variable {K : Type} [Field K] [NumberField K] {C : Type} [Field C] [Algebra O C] {i : K →+* C} {j : 𝓞 K →+* O}
  {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) {φ : G.left ⟶ P.A.left}
end Lie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
section Generic
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C] (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)
end Generic
variable {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ} {X : CMObj H K ρ σ₁ p q} {FP : GenFib (X.A true).pol}
  {FQ : GenFib (X.A false).pol} {FB : GenFib X.B.pol}
  {MP : Fin p → ((Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))} {MQ : Fin q → ((Fin FQ.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))}
  {τ : 𝓞 E →+* 𝓞 K}
section Main
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C] (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)
end Main
end GlobalTheory.LieIndex


