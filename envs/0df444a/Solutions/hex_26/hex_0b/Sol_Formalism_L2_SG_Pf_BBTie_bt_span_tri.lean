-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_span_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:18.748207+00:00
-- url     : https://prove2.me/submissions/5da854a0-2a9e-4f6c-ba0a-80838cfc4236

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_c5.hex_e9.Thm_Formalism_L2_SG_Pf_BBTie_bt_frameAct_comp
import Theorems.hex_77.hex_89.Thm_Formalism_L2_SG_Pf_BBTie_bt_frameAct_one
import Theorems.hex_91.hex_99.Thm_Formalism_L2_SG_Pf_BBTie_bt_tri
import Theorems.hex_81.hex_74.Thm_Formalism_L2_SG_Pf_BBTie_bt_unitri_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution {n : ℕ} (φ : Fin n → (D.s.atP p).Ep)
    (hφ : ∀ c b : Fin n, c ≤ b → ∃ k ∈ (Z.M p).L.O, φ b = k * φ c)
    (v : Fin n → (VS D).V) (ξ : Matrix (Fin n) (Fin n) (𝓞 D.host.E))
    (h1 : ∀ a b, b < a → ξ a b = 0) (h2 : ∀ a, ξ a a = 1) :
    Submodule.span (Z.M p).L.O (Set.range fun b => φ b • baseChange₂ D p (frameAct v ξ⁻¹ b)) =
      Submodule.span (Z.M p).L.O (Set.range fun b => φ b • baseChange₂ D p (v b)) := by
  have hinv := inv_unitri ξ h1 h2
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact bt_tri Z p φ hφ v _ hinv.1 b
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have e : v = frameAct (frameAct v ξ⁻¹) ξ := by
      rw [bt_frameAct_comp, Matrix.nonsing_inv_mul ξ (bt_unitri_det ξ h1 h2), bt_frameAct_one]
    have := bt_tri Z p φ hφ (frameAct v ξ⁻¹) ξ h1 b
    rw [← e] at this
    exact this
end Formalism.L2.SG.Pf.BBTie
