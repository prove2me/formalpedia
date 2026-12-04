-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.localization_le_of_le_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:12:31.281904+00:00
-- url     : https://prove2.me/submissions/61b7c8bd-e831-412b-9d26-bc6bc3b3e8c8

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_8a.hex_66.Thm_Formalism_L2_SG_Pf_BBTie_bt_le_locP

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (P : Ideal (𝓞 E)) [P.IsPrime] (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.localization₂ P (Formalism.HermitianLatticesTheory.localization₂ P L) = Formalism.HermitianLatticesTheory.localization₂ P L := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hx⟩ := hx
    exact show ∃ s ∈ P.primeCompl, s • x ∈ L from ⟨t * s, P.primeCompl.mul_mem ht hs, by rw [mul_smul]; exact hx⟩
  · exact bt_le_locP P _
end Formalism.L2.SG.Pf.BBTie
