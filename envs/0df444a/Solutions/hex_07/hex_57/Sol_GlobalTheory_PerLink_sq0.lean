-- Prove2me | solution 1 for GlobalTheory.PerLink.sq0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:10.102006+00:00
-- url     : https://prove2.me/submissions/da372cd2-c49c-4fde-b75d-8727f1221d03

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerLink
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
attribute [local instance] opModule isCentralScalar_kaehler isScalarTower_kaehler
namespace GlobalTheory.PerLink
theorem _root_.solution (U : A.left.affineOpens) (ℓ : Ω[Sec (str A) U.1⁄ℂ] →+ (Fin g → Hol (W u U.1)))
    (h : ∀ b ω, ℓ (b • ω) = valHom u U.1 b • ℓ ω) (b : Sec (str A) U.1) :
    i0 u U (valHom u U.1 b) = phi (valHom u U.1) ℓ h (TrivSqZeroExt.inl b) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_phi]
    exact Charts.sh_refl (K := ch u) (k := U) le_rfl _
  · rw [snd_phi, TrivSqZeroExt.snd_inl, map_zero]
    rfl
end GlobalTheory.PerLink
