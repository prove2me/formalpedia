-- Prove2me | solution 1 for Formalism.L2.SG.MassDataConc.scaled_volume_level_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:18.979513+00:00
-- url     : https://prove2.me/submissions/0ac9dd07-fadd-4a65-a9cb-30ffd6ecde59

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.MassDataConc
open Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
  (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X))
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (T : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (sd C Th : ℝ) (R : AnRest)
namespace Formalism.L2.SG.MassDataConc
theorem _root_.solution (hV : 0 < X.volK2) (A : AnIn) :
    (Real.sqrt (c0X X u FdN * c0X X u' FdN'))⁻¹ * X.volK2 =
      (Real.sqrt ((bOf X hb hK FdN FdN' u u' X0 L A).c0 * (bOf X hb hK FdN FdN' u u' X0 L A).c0'))⁻¹ := by
  have h1 : c0X X u FdN = X.volK2 * (bOf X hb hK FdN FdN' u u' X0 L A).c0 := by
    change X.volK2 * (X.muN u FdN).toReal * (X.muH u Set.univ).toReal / (Module.finrank ℂ (X.Vpi u) : ℝ) =
      X.volK2 * ((X.muN u FdN).toReal * (X.muH u Set.univ).toReal / (Module.finrank ℂ (X.Vpi u) : ℝ))
    ring
  have h2 : c0X X u' FdN' = X.volK2 * (bOf X hb hK FdN FdN' u u' X0 L A).c0' := by
    change X.volK2 * (X.muN u' FdN').toReal * (X.muH u' Set.univ).toReal / (Module.finrank ℂ (X.Vpi u') : ℝ) =
      X.volK2 * ((X.muN u' FdN').toReal * (X.muH u' Set.univ).toReal / (Module.finrank ℂ (X.Vpi u') : ℝ))
    ring
  rw [h1, h2]
  generalize (bOf X hb hK FdN FdN' u u' X0 L A).c0 = a
  generalize (bOf X hb hK FdN FdN' u u' X0 L A).c0' = b
  rw [show X.volK2 * a * (X.volK2 * b) = X.volK2 ^ 2 * (a * b) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hV.le, mul_inv, mul_right_comm, inv_mul_cancel₀ hV.ne', one_mul]
end Formalism.L2.SG.MassDataConc
