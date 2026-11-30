-- Prove2me | Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:50:53.230304+00:00
-- url     : https://prove2.me/theorems/d4de7dd0-5286-46ab-a4e6-3f6ce781a1f1
-- title:
--   Commute Avr Bvr Of Commute Site Ops
-- statement:
--   Definitions and structural lemmas for Commute Avr Bvr Of Commute Site Ops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteAvrBvrOfCommuteSiteOps.lean

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_6d.hex_3d.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dri_Dr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
noncomputable def cDr (L : LevelData A r) : A →+* A := cj L.Dr L.Dri (Dr_Dri L) (Dri_Dr L)
noncomputable def cDrb (L : LevelData A r) : A →+* A := cj L.Drb L.Drbi (Drb_Drbi L) (Drbi_Drb L)
noncomputable def cZ (L : LevelData A r) : A →+* A := cj L.ζ L.ζi L.ζ_ζi L.ζi_ζ
noncomputable def cZb (L : LevelData A r) : A →+* A := cj L.ζb L.ζbi L.ζb_ζbi L.ζbi_ζb
structure Eff (L : LevelData A r) (φ : A →+* A) (t t' : ℂ) : Prop where
  al : ∀ z, φ (algebraMap ℂ A z) = algebraMap ℂ A z
  f : ∀ x ∈ L.fns, φ x = x
  P : ∀ Y, φ (L.Ar Y) = L.Ar (Y + t) ∧ φ (L.Br Y) = L.Br (Y + t)
  M : ∀ Y, φ (L.Avr Y) = L.Avr (Y - t') ∧ φ (L.Bvr Y) = L.Bvr (Y - t')
end
end Formalism.FourierDecayAlt.TL


