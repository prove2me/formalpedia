-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBrDiv.mu_constant_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:33:33.818924+00:00
-- url     : https://prove2.me/submissions/00c3481f-ee1b-4aed-a9a2-390dad4428e0

import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Theorems.hex_61.hex_ae.Thm_Formalism_LFunctionChainParameters_LBrDiv_dual_slopes
import Theorems.hex_ad.hex_96.Thm_Formalism_LFunctionChainParameters_LBrDiv_mu_log_conductor
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_d1.hex_f9.Thm_Formalism_HN_dual_polygon_identity
import Theorems.hex_00.hex_99.Thm_Formalism_HN_lattice_rerealization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBrDiv
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBrDiv
theorem _root_.solution : MuCCOfRows := by
  intro I m F D hD XE hXE hX' R hR ψ hψ
  obtain ⟨hinj, hnorm, hcc⟩ := hψ
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨dfg, _⟩ := dual_polygon_identity F.K (Fin D → F.K) (Fin D) (Pi.basisFun F.K (Fin D)) XE hXE R hR.fg
    hR.span_eq_top
  obtain ⟨_, _, r3, _, r5, _⟩ := lattice_rerealization F.K (Module.Dual F.K (Fin D → F.K)) (Fin D) F.Wd F.κ
    (Pi.basisFun F.K (Fin D)).dualBasis (dualFrame XE) F.b' F.X' ψ (Formalism.HN.DualPolygon.dualFrame_unit XE hXE) hX' hinj hnorm
    (dualLat R) dfg
  obtain ⟨s1, s2, _⟩ := dual_slopes F.K (Fin D → F.K) (Fin D) (Pi.basisFun F.K (Fin D)) XE hXE R hR.fg
    hR.span_eq_top
  have m1 := mu_log_conductor F.K D hD XE hXE R hR
  constructor
  · rw [hcc]
    have : muDef F.b' F.X' ((dualLat R).map (ψ.restrictScalars (𝓞 F.K)))
        = muDef (Pi.basisFun F.K (Fin D)).dualBasis (dualFrame XE) (dualLat R) := by
      unfold muDef
      rw [r3]
    rw [this, s1, m1]
    ring
  · rw [hcc]
    have : muMinDef F.b' F.X' ((dualLat R).map (ψ.restrictScalars (𝓞 F.K)))
        = muMinDef (Pi.basisFun F.K (Fin D)).dualBasis (dualFrame XE) (dualLat R) := by
      unfold muMinDef
      rw [r5]
    rw [this, s2]
end Formalism.LFunctionChainParameters.LBrDiv
