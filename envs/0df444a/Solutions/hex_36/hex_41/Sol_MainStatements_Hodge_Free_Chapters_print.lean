-- Prove2me | solution 1 for MainStatements.Hodge.Free.Chapters.print
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:48:53.893029+00:00
-- url     : https://prove2.me/submissions/5c474224-1c1b-42e0-8b22-96e96bc9dba4

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_86.hex_12.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_SchemeModels
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_56.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_Development
import Theorems.hex_fc.hex_1b.Thm_MainStatements_Hodge_Free_wedge_alt
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.CechDR
open MainStatements MainStatements.Hodge MainStatements.Hodge.Free
namespace MainStatements.Hodge.Free
namespace Chapters
theorem _root_.solution (h : Chapters) (h₁ : GlobalTheory.SpreadingModels.SchemeModels)
    (h₂ : GlobalTheory.SpreadingModels.Spreads (fun _ _ f => Smooth f)) (h₃ : GlobalTheory.SpreadingModels.Spreads (fun _ _ f => IsProper f))
    (ht : PositivityTheory.ObstructionTrivialLocus.TrivLocus) (hk : PositivityTheory.ObstructionTrivialLocus.KFinite) : GlobalTheory.Published.AbelianHodgeDeRham := by
  have low := h.low h.dict
  have htpy := h.htpy h.cx
  have qc := h.qcalc h.cx
  have fub := h.fubini h.cx
  have aff := h.affacyc h.cx htpy
  have des := h.descent h.cx htpy qc fub aff
  have sbc := h.sysbc des low
  have par := h.par h.cot h.stein
  have axo := h.axo des low sbc h.stein
  have axf := h.axform h.cot h.stein par
  have cmp := h.cmp h.cx
  have hopf := h.hopf htpy qc fub aff des low axo
  have perf := h.perf h₁ h₂ h₃ des low sbc (h.fincoh cmp) (h.perfnoeth h.cx h.dict) h.perfbase
  have van := h.van h.cx cmp
  have fbc := h.flatbc des low sbc
  have h1f := h.h1field fbc (h.h1le des low h.stein van hopf (h.hopfle h.cx h.dict low))
    (h.h1ge ht hk fbc h.feweqn h.stalkdim)
  have wf := h.wedgefield2 des low h.stein h1f van hopf (h.hopffield h.cx h.dict low)
  have h1 := h.h1all des low sbc perf h.stein h1f
    (h.smalllift des low sbc axo (h.noprim des low h.stein axo wf)) h.perfvb
  obtain ⟨obc, w⟩ := h.oside des low sbc perf h.stein h1 wf hopf h.perfh1 h.perfh2 (h.wedgeof low)
  have bi := h.bi des low h.stein par axo axf
  have fr : AllAb fun _ _ A _ _ ↦ Framed (OAff A.hom) := fun R _ A _ g hA hg ↦
    ⟨h.stein R A g hA hg, (par R A g hA hg).1, (par R A g hA hg).2.1, (par R A g hA hg).2.2.1⟩
  have deg : DegenSt := fun R _ A _ g hA hg ↦
    have c := h.closed h.twoform R _ _ (fr R A g hA hg) (bi R A g hA hg)
    ⟨c, h.lift h.oneform h.twoform R _ _ (fr R A g hA hg) (bi R A g hA hg) c⟩
  have wh : WedgeHypSt := fun R _ A _ g hA hg ↦
    h.hyp2 h.oneform h.twoform R _ _ (fr R A g hA hg) (h1 R A g hA hg).1 (h1 R A g hA hg).2.1 (deg R A g hA hg).1
      (deg R A g hA hg).2 (w R A g hA hg)
      (h.alt h.oneform h.twoform R _ _ (fr R A g hA hg) (bi R A g hA hg) (deg R A g hA hg).1 (deg R A g hA hg).2
        (wedge_alt (w R A g hA hg)))
  exact h.final h.stein par h1 deg wh obc (h.formbc h.stein par)
end Chapters
end MainStatements.Hodge.Free
