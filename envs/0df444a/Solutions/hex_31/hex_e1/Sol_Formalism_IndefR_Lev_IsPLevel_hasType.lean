-- Prove2me | solution 1 for Formalism.IndefR.Lev.IsPLevel.hasType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:00:43.570091+00:00
-- url     : https://prove2.me/submissions/fbb472e6-814d-4051-956c-9f7b99b96626

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Theorems.hex_76.hex_b7.Thm_Formalism_IndefR_Lev_mem_levA
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_9d.hex_df.Thm_Formalism_IndefR_Lev_levFn_withP
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
namespace Formalism.IndefR.Lev
namespace IsPLevel
theorem _root_.solution {P : Formalism.L2.DIV.LevelP L.Pg L.r ℂ} {F : GA D V → ℂ} (hF : IsPLevel V β L P F) :
    HasType V β (withP L P) F := by
  intro κ hκ h
  obtain ⟨hG, hl⟩ := mem_levA.mp hκ
  have hl' : finE V κ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L ∧
      Formalism.L2.DIV.rTup β L (finE V κ) ∈ P.H := hl
  have hlift : IsLevelLift V β L (Formalism.L2.DIV.rTup β L (finE V κ)) κ := And.intro hG (And.intro hl'.1 rfl)
  have hsp : actG0 V β L (Formalism.L2.DIV.rTup β L (finE V κ)) F h =
      (levChi V β (flagL L) κ)⁻¹ * F (h * κ) := level_action_spec hF.1 ⟨κ, hlift⟩ κ hlift h
  have hp : actG0 V β L (Formalism.L2.DIV.rTup β L (finE V κ)) F h =
      ((P.chi ⟨_, hl'.2⟩ : ℂˣ) : ℂ) * F h := congrFun (hF.2 ⟨_, hl'.2⟩) h
  rw [hp] at hsp
  have n := levChi_ne_zero (V := V) (β := β) (flagL L) κ
  have hc : levChi V β (withP L P) κ = ((P.chi ⟨_, hl'.2⟩ : ℂˣ) : ℂ) * levChi V β (flagL L) κ := by
    have he : Formalism.L2.DIV.ext1 P.H P.chi (Formalism.L2.DIV.rTup β L (finE V κ)) = P.chi ⟨_, hl'.2⟩ :=
      dif_pos hl'.2
    unfold levChi
    rw [levFn_withP, Units.val_mul, he]
  have key : F (h * κ) = levChi V β (flagL L) κ * (((P.chi ⟨_, hl'.2⟩ : ℂˣ) : ℂ) * F h) := by
    rw [hsp, ← mul_assoc, mul_inv_cancel₀ n, one_mul]
  rw [hc, key]
  ring
end IsPLevel
end Formalism.IndefR.Lev
