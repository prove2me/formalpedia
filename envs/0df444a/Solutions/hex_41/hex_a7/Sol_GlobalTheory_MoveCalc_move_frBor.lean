-- Prove2me | solution 1 for GlobalTheory.MoveCalc.move_frBor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:57.823335+00:00
-- url     : https://prove2.me/submissions/e2c125fa-f6dc-4c08-9103-e669dddea133

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_6a.hex_b8.Thm_GlobalTheory_MoveCalc_pulls_iff
import Theorems.hex_59.hex_94.Thm_GlobalTheory_MoveCalc_pulls_of_carry
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_MoveCalc_cubIso_unique
import Theorems.hex_6b.hex_8f.Thm_GlobalTheory_MoveCalc_frMove_iff_carry
import Theorems.hex_02.hex_f3.Thm_GlobalTheory_MoveCalc_exists_section
import Theorems.hex_04.hex_98.Thm_GlobalTheory_MoveCalc_isCombAt_push
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.MoveCalc
theorem _root_.solution {ρ : Xo.X ⟶ Xo.X} {ν : SABMap Xo.univ.t Xo.univ.t ρ} {S : Type} [CommRing S] [Algebra c.F S]
    {t : Ix Dw → Sˣ} {y y' z z' : FrPt Xo c S}
    (h : FrBor t y z) (hy : FrMove ρ ν y y') (hz : FrMove ρ ν z z') : FrBor t y' z' := by
  obtain ⟨hx, hu, pm, w, hf, hs, hw, hc⟩ := frMove_iff_carry.1 hy
  obtain ⟨hx', hu', pm', w', hf', hs', hw', hc'⟩ := frMove_iff_carry.1 hz
  obtain rfl := cubIso_unique hw hw'
  obtain ⟨gx, gu, q, qs, qf, qa⟩ := h
  obtain ⟨σ, hσ⟩ := exists_section ν hx' hf' hs'
  have es : (σ ≫ q ≫ pm) ≫ (snd (Over.mk y'.x) Xo.univ.t.G).left = (snd (Over.mk z'.x) Xo.univ.t.G).left := by
    rw [Category.assoc, Category.assoc, hs, ← Category.assoc q, qs, ← hs', ← Category.assoc, hσ, Category.id_comp]
  refine ⟨by rw [hx', gx, hx], fun τ i => ?_, σ ≫ q ≫ pm, es, ?_,
    (pulls_iff es (fun i => scal y'.x (t none : S) i * y'.s.f i) z'.s.f).2
      (pulls_of_carry Xo.univ.t.PP.isLB hσ hs' qs (hc.smul hs hf (toΓ S (t none : S))) hc'
        ((pulls_iff qs (fun i => scal y.x (t none : S) i * y.s.f i) z.s.f).1 qa))⟩
  · obtain ⟨cf, c₁, c₂, c₃⟩ := gu τ i
    refine ⟨cf, c₁, c₂, ?_⟩
    rw [hu' τ i, show y'.u τ = fun j => y.u τ j ≫ ν.φ from funext (hu τ)]
    exact isCombAt_push ν hx c₃
  · rw [Category.assoc, Category.assoc, hf, qf, ← hf', ← Category.assoc σ, hσ, Category.id_comp]
end GlobalTheory.MoveCalc
