-- Prove2me | solution 1 for GlobalTheory.GtDict.qk_equiv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:34.984362+00:00
-- url     : https://prove2.me/submissions/5c297bbf-87e4-41fa-8a13-1f4d4a52c084

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Theorems.hex_d7.hex_87.Thm_P2M_GlobalTheory_GtDict_ex__eq_iff_40bae620818f
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_GtDict_qk_equiv_add
import Theorems.hex_c9.hex_d7.Thm_GlobalTheory_TorusExt_isIota_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtDict
variable {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.GtDict
theorem _root_.solution (k : ℕ) [NeZero k] (la la' : d.A.La) :
    Out.QkPt.Equiv D₀ ℂ (d.qk k la) (d.qk k la') ↔ ∃ m, la' = la + k • m := by
  refine ⟨fun ⟨z, hz, h, h₁, h₂⟩ => ?_, fun ⟨m, hm⟩ => hm ▸ d.qk_equiv_add k la m⟩
  obtain ⟨y, rfl⟩ := d.eX.surjective z
  obtain rfl : h = d.ex₀ (d.A.P0 (AnArc.La.mk y 0 0)) := TorusExt.isIota_unique h₁ (d.iota (AnArc.La.mk y 0 0))
  obtain ⟨n, hn, e⟩ := (d.ex₀_eq_iff _ _).1 (TorusExt.isAdd_unique h₂ (d.add _ _))
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hy : la'.y = la.y + k • y := d.eX.injective (by simpa using hz)
  have e' : d.A.P0 (la' - (la + k • (AnArc.La.mk y 0 0 + n))) = 0 := by
    rw [map_sub, map_add, map_nsmul, map_add, ← e, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [smul_add, smul_sub, smul_inv_smul₀ hk]
    abel
  refine ⟨AnArc.La.mk y 0 0 + n, sub_eq_zero.1 ?_⟩
  have hy' : (la' - (la + k • (AnArc.La.mk y 0 0 + n))).y = 0 := by simp [hy, hn]
  generalize la' - (la + k • (AnArc.La.mk y 0 0 + n)) = m at e' hy'
  have hl : m.l = 0 := Subtype.ext (by simpa [hy'] using congrArg Prod.snd e')
  refine AnArc.La.ext hy' (AddMonoidHom.ext fun x => ?_) hl
  simpa [hy', hl] using congrArg (fun v : d.A.V => v.1 x) e'
end GlobalTheory.GtDict
