-- Prove2me | solution 1 for GlobalTheory.AnPairing.famFn_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:04.882272+00:00
-- url     : https://prove2.me/submissions/adfa32ae-fcb6-47be-92cf-d8d4c083e4fe

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_AnPairing_exists_phi_eq_shift
import Theorems.hex_35.hex_21.Thm_GlobalTheory_AnPairing_fam_ext_fn
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_AnPairing_famFn_smul
import Theorems.hex_10.hex_ac.Thm_GlobalTheory_AnArc_shift_comm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution (k : ℕ) [NeZero k] (la la' : d.A.La)
    {w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.qk k la).g.b) (DegPre.lineε k))}
    {w' : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.qk k la').g.b) (DegPre.lineε k))} (hw : w.IsGen) (hw' : w'.IsGen)
    {s s₁ s₂ s₃ s₄ : Fam D ℂ k} (h₁ : PhiRel D ℂ k (d.qk k la') w' s s₁) (h₂ : PhiRel D ℂ k (d.qk k la) w s₁ s₂)
    (h₃ : PhiRel D ℂ k (d.qk k la) w s s₃) (h₄ : PhiRel D ℂ k (d.qk k la') w' s₃ s₄) :
    s₂ = eTwoPi (-(d.A.EF la la' / k)) • s₄ := by
  obtain ⟨c, -, hc⟩ := exists_phi_eq_shift d k la w hw
  obtain ⟨c', -, hc'⟩ := exists_phi_eq_shift d k la' w' hw'
  refine fam_ext_fn d fun β => ?_
  obtain ⟨α, rfl⟩ : ∃ α, β = α + la'.y + la.y := ⟨β - la.y - la'.y, by abel⟩
  rw [famFn_smul, hc _ _ h₂, hc' _ _ h₁, add_right_comm, hc' _ _ h₄, hc _ _ h₃, map_smul, map_smul, AnArc.shift_comm]
  simp only [smul_smul]
  congr 1
  ring
end GlobalTheory.AnPairing
