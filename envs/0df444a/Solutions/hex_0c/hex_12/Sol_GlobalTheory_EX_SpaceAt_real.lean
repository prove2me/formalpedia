-- Prove2me | solution 1 for GlobalTheory.EX.SpaceAt.real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:50.910723+00:00
-- url     : https://prove2.me/submissions/0f2990eb-e0c6-4cf8-ac92-1219b9c176f0

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointConductorPlacesExcludedSet
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_4d.hex_8a.Thm_Formalism_L2_Theta_VolTieG_hermVolTied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EX
namespace SpaceAt
theorem _root_.solution {X : DivX D} {EX : ErrX D} {lev : LevelData D} {nch : NChoice D} {th : ThetaX D} {C : CharFrame D}
    {Tp : TupTied D C nch} (h : SpaceAt X EX lev nch th C Tp) :
    Formalism.L2.Theta.RealTied D ∧ Formalism.L2.Herm.VolumeCompatible D := by
  obtain ⟨-, -, -, -, -, ⟨Hm, dt, A, H, -⟩, -⟩ := h
  exact ⟨H.real, H.real.vol.hermVolTied⟩
end SpaceAt
end GlobalTheory.EX
