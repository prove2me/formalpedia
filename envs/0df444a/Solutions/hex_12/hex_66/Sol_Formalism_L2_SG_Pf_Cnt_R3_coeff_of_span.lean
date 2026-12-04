-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.coeff_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:51:47.769262+00:00
-- url     : https://prove2.me/submissions/a4b4e12c-6035-4b40-976d-2233f4a4de81

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB
omit hB
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution {z : (VS D).V} (hz : z ≠ 0) {c : D.host.E}
    (h : c • z ∈ Submodule.span (𝓞 D.host.E) {z}) : ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 h
  rw [smulO] at ho
  exact ⟨o, smul_left_injective D.host.E hz ho⟩
end Formalism.L2.SG.Pf.Cnt.R3
