-- Prove2me | solution 1 for GlobalTheory.LocSame.span_le_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:55.777641+00:00
-- url     : https://prove2.me/submissions/dbea6931-c03c-4b78-8c62-c8d8f8c47009

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatumStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruenceStatement
import Definitions.hex_22.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermsSameDoubleCosetSameLocalData
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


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
open GlobalTheory GlobalTheory.LocSame
variable {K W : Type} [CommRing K] [AddCommGroup W] [Module K W] {n : ℕ}
namespace GlobalTheory.LocSame
theorem _root_.solution {f g : Fin n → W} (h : Tri K f g) (j : ℕ) :
    Submodule.span K (g '' {c | c.val < j}) ≤ Submodule.span K (f '' {c | c.val < j}) := by
  obtain ⟨A, hA, hc⟩ := h
  rw [Submodule.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [hc b]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases hab : b < a
  · rw [hA.1 a b hab, zero_smul]; exact Submodule.zero_mem _
  · have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.1 (not_lt.1 hab)
    have hb' : b.val < j := hb
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, lt_of_le_of_lt hab' hb', rfl⟩)
end GlobalTheory.LocSame
