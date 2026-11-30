-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.exists_universal_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:38.738468+00:00
-- url     : https://prove2.me/submissions/d70cff06-bc7e-46cf-95b1-76fc7250a84d

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution (b : Sp k ⟶ S) :
    ∃ t₀ : Over.mk (spMap (algebraMap k (AddMonoidAlgebra k X)) ≫ b) ⟶ splitTorus S X,
      ∀ χ, charVal t₀ χ = AddMonoidAlgebra.single χ 1 := by
  obtain ⟨t, ht⟩ := (GlobalTheory.T.charVal_multiplicative S X (AddMonoidAlgebra k X)
    (spMap (algebraMap k (AddMonoidAlgebra k X)) ≫ b)).2.2.2.2.1 (AddMonoidAlgebra.of k X)
  exact ⟨t, fun χ => by simpa using ht χ⟩
end GlobalTheory.CompanionTheory.Ar.TsField
