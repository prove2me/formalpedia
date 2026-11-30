-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Lrep_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:55:47.902467+00:00
-- url     : https://prove2.me/submissions/e826d3e1-7176-4255-b11a-0074a278fef0

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_69.hex_e5.Thm_P2M_Formalism_L2_SG_Pf_gmap_inf__d4ed12e58a2b
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_SG_Pf_gmap_toO
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat
import Theorems.hex_a9.hex_db.Thm_Formalism_L2_SG_Pf_Xsp_mapL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) :
    Lrep (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) = Formalism.HermitianLatticesTheory.gmap β (Lrep Λ F) := by
  rw [Lrep, Lrep, gmap_inf', gmap_toO, Xsp_mapL, orth_map_sat β hβ]
end Formalism.L2.SG.Pf
