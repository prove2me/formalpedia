-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PairValG.volIdxFinP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:04:53.428902+00:00
-- url     : https://prove2.me/submissions/77876d9d-7300-49d7-bdf8-53263571655c

import Mathlib
import Definitions.hex_c0.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_Development
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_InvMulMemOfScaledEntriesCongr
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_89.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_VolumeIndexRepresentationOfData
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Theorems.hex_25.hex_bd.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_commens
import Theorems.hex_78.hex_31.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_stClosed
import Theorems.hex_2e.hex_e6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_bounded
import Theorems.hex_6c.hex_58.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_congruence
import Theorems.hex_da.hex_0a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_stable
import Theorems.hex_6e.hex_b3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_finite_of_hyps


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PairValG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.PairValG
theorem _root_.solution (hyps : Formalism.L2.SG.Pf.StabilizerIndexVolumes.Hyps D u u' F0 what₂)
    (hDel : ∀ δ M, Formalism.L2.SG.Pf.StabilizerIndexVolumes.DeltaAE D δ M)
    (hAbdd : ∀ δ M, Formalism.L2.SG.Pf.StabilizerIndexVolumes.ABddOf D u u' F0 what₂ δ M)
    (hAcong : ∀ δ M, Formalism.L2.SG.Pf.StabilizerIndexVolumes.ACong D u u' F0 what₂ δ M) :
    Formalism.L2.SG.Pf.RelativeIndexFlags.VolIdxFinP D u u' F0 what₂ := fun δ M =>
  Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_finite_of_hyps D u u' F0 what₂ δ M hyps Formalism.L2.SG.Pf.StabilizerIndexVolumes.commens
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed (hDel δ M) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_a_stable D u u' F0 what₂ δ M) (hAbdd δ M)
    (hAcong δ M) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable D u u' F0 what₂ δ M) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_bounded D u u' F0 what₂ δ M)
    (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_congruence D u u' F0 what₂ δ M)
end Formalism.L2.SG.Pf.PairValG
