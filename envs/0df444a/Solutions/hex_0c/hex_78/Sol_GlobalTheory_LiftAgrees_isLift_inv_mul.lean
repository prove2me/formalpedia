-- Prove2me | solution 1 for GlobalTheory.LiftAgrees.isLift_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:53.718544+00:00
-- url     : https://prove2.me/submissions/68c2c8fe-8129-4b4e-8ecb-e0af995bdb76

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftAgrees
open Formalism.IndefR Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LiftAgrees
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
    {g : Formalism.L2.DIV.G0 L.Pg L.r} {κ k : GA D V} (hκ : Lev.IsLevelLift V β L g κ) (hk : Lev.IsLevelLift V β L g k) :
    Lev.IsLevelLift V β L 1 (κ⁻¹ * k) := by
  have h1 : Lev.finE V (κ⁻¹ * k) ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L := by
    rw [map_mul, map_inv]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hκ.2.1) hk.2.1
  refine ⟨(GfC V).mul_mem ((GfC V).inv_mem hκ.1) hk.1, h1, ?_⟩
  have h2 := Formalism.L2.DIV.rTup_mul hκ.2.1 h1
  rw [← map_mul, mul_inv_cancel_left, hκ.2.2, hk.2.2] at h2
  exact (mul_eq_left.1 h2.symm)
end GlobalTheory.LiftAgrees
