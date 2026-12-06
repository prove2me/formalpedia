-- Prove2me | solution 1 for GlobalTheory.LocExt.ext_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:35.123659+00:00
-- url     : https://prove2.me/submissions/37967a70-607f-45fa-8396-87df8e2fca37

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_LocExt_locEquiv_ext
import Theorems.hex_35.hex_62.Thm_GlobalTheory_LocExt_locEquiv_unitary
import Theorems.hex_1c.hex_8e.Thm_GlobalTheory_LocExt_locEquiv_unique
import Theorems.hex_a6.hex_e0.Thm_GlobalTheory_LocExt_locEquiv_img
import Theorems.hex_65.hex_9f.Thm_GlobalTheory_LocExt_locEquiv_NU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocExt
namespace GlobalTheory.LocExt
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D), ∀ (p : PlF D), ∀ γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT, ∃ g, Ext p γ g ∧ LocNG.IsUnitary (locH Z p) g ∧ (∀ g', Ext p γ g' → g' = g) ∧ (∀ Λ : Submodule (𝓞 D.host.E) (VS D).V, LocNG.img (M := Z.M p) g (lattice₂ D Z.M p Λ) = lattice₂ D Z.M p (Formalism.HermitianLatticesTheory.gmap γ Λ)) ∧ ∀ {T : D.host.E} (F : LFlag (VS D) D.R.rS T), γ ∈ Formalism.L2.SG.NGData.NRat F → g ∈ NU (locH Z p) (scaled Z p (frame F)) := by
  intro D Z p γ hγ
  exact ⟨locEquiv p γ, locEquiv_ext p γ, locEquiv_unitary Z p γ hγ, fun g' h => locEquiv_unique p γ g' h,
    fun Λ => locEquiv_img Z p γ Λ, fun F hN => locEquiv_NU Z p γ F hN⟩
end GlobalTheory.LocExt
