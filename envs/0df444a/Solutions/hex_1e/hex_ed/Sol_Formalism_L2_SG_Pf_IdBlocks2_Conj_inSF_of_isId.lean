-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Conj.inSF_of_isId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:22.907397+00:00
-- url     : https://prove2.me/submissions/a08c505d-76c1-4902-9aff-0d8ba068811f

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_3b.hex_29.Thm_Formalism_L2_SG_FourParts_isInS_mk
import Theorems.hex_a7.hex_70.Thm_Formalism_L2_SG_FourParts_isInS_of_isIdT
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_fe.hex_9a.Thm_PI_InSClassConstW_inSFun_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {X} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
theorem _root_.solution (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') (ht : t.isId) :
    (∀ b : Fin D.R.rS, t.lin (X.eX b) - X.eX b ∈ Xl X b.1) ∧
      t.lin (X.zu u') - X.zu u ∈ Submodule.span D.host.E (Set.range X.eX) := by
  have h1 := Formalism.L2.SG.FourParts.isInS_of_isIdT ht
  have h2 := (Formalism.L2.SG.FourParts.isInS_mk (PI.InSClassConstW.inSFun_all _ _ _) ⟨t.frame, t.rep.2.2.2.2⟩).1 h1
  have hfe : ∀ b, t.frame.fl.e b = t.lin ((X.Fu u').e b) := by
    intro b
    unfold GTerm.frame mapLF
    split_ifs with h
    · rfl
    · exact absurd t.rep.2.2.1 h
  have hfz : t.frame.fl.z = t.lin ((X.Fu u').z) := by
    unfold GTerm.frame mapLF
    split_ifs with h
    · rfl
    · exact absurd t.rep.2.2.1 h
  obtain ⟨he, hz⟩ := h2
  refine ⟨fun b => ?_, ?_⟩
  · have := he b
    change t.frame.fl.e b - (X.Fu u).e b ∈
      Submodule.span D.host.E ((X.Fu u).e '' {i | i.1 < b.1}) at this
    rw [hfe] at this
    rwa [X.Fu_e, X.Fu_e] at this
  · have := hz
    change t.frame.fl.z - (X.Fu u).z ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) at this
    rw [hfz] at this
    rwa [X.flagZVector, X.flagZVector, X.Fu_e] at this
end Formalism.L2.SG.Pf.IdBlocks2.Conj
