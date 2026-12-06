-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LemDd.Tw.InfParts_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:27:59.101647+00:00
-- url     : https://prove2.me/submissions/687898e6-4e25-4829-abd6-52ed156c7b07

import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
import Definitions.hex_1f.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfPartsHolds
import Theorems.hex_22.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512
import Theorems.hex_a5.hex_12.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_infOf_sum
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_3b.hex_6e.Thm_P2M_PIW_ENSpec_forall__ofFn_a8a2da7e4e0d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd PositivityTheory.Rg.BcB.F.LemDd.Tw
namespace PositivityTheory.Rg.BcB.F.LemDd.Tw
theorem _root_.solution : InfParts := by
  intro E _ _ _ N t P τ hg hu hp
  have h := InfinitesimalSumDecomposition.infOf_sum τ t hg hu (List.ofFn fun i => P.m i τ) (by
    unfold TreeParts at hp
    rw [← hp]
    exact InfinitesimalSumDecomposition.forall₂_ofFn _ _ fun i => P.inf i τ)
  rwa [List.sum_ofFn] at h
end PositivityTheory.Rg.BcB.F.LemDd.Tw
