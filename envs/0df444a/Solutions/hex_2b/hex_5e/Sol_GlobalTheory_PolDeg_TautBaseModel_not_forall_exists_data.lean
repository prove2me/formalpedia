-- Prove2me | solution 1 for GlobalTheory.PolDeg.TautBaseModel.not_forall_exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:55.712082+00:00
-- url     : https://prove2.me/submissions/17910397-1cdf-4ce2-9e1b-c243eefd74fc

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_fc.hex_94.Thm_GlobalTheory_PolDeg_TautBaseModel_not_exists_data_of_not_symm
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_c7.Thm_GlobalTheory_MatchRigid_IsTransport_torus
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)
namespace GlobalTheory.PolDeg.TautBaseModel
theorem _root_.solution : ¬ ∀ {o W : Type} [CommRing o] [CommRing W] [IsDomain W] [IsLocalRing W] [IsNoetherianRing W]
    (T : TautBase o W) (N m n : ℕ) [IsDomain (MvPowerSeries (Fin N) W)]
    (ε : Fin N → LinearMap.BilinForm ℤ (Fin T.r → ℤ)),
    ∃ (Q : Data (MvPowerSeries (Fin N) W)) (e : Q.X ≃+ (Fin T.r → ℤ)) (β : Q.B.left ⟶ T.B.left),
      IsGrpPullback Q.B T.B (spMap MvPowerSeries.C) β ∧
      (∀ a, (Q.c a).left ≫ β = spMap MvPowerSeries.C ≫ (T.c₀ (e a)).left) ∧
      ∀ a b, ∃ k : (FractionRing (MvPowerSeries (Fin N) W))ˣ,
        (k : FractionRing (MvPowerSeries (Fin N) W)) = Taut.perFactor W m N n T.r ε (e a) (e b) ∧ Q.TauCoord a b k := by
  intro h
  haveI : IsDomain (MvPowerSeries (Fin 1) ℚ) := NoZeroDivisors.to_isDomain _
  obtain ⟨ε, hε⟩ := not_exists_data_of_not_symm
  obtain ⟨Q, e, -, -, -, h₁⟩ := h (TautBase.torus (RingHom.id ℚ) 2 1 0 (fun _ _ => rfl)) 1 1 1 ε
  exact hε ⟨Q, e, h₁⟩
end GlobalTheory.PolDeg.TautBaseModel
