-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.capEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:40:53.091311+00:00
-- url     : https://prove2.me/submissions/6179abae-a13b-4365-98e4-64d981b27f2b

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
import Definitions.hex_86.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapacityEquivalence
import Theorems.hex_0d.hex_ac.Thm_GlobalTheory_CompanionTheory_EGlue_adjoin_lie_equiv
import Theorems.hex_5c.hex_89.Thm_GlobalTheory_CentreSmooth_cap_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue
theorem _root_.solution : CapEquiv := by
  intro E _ _ _ N U T ψ m hU hT hψ hc τ u
  rw [← (adjoin_lie_equiv T hU hT (GlobalTheory.CentreSmooth.cap_mem τ u) ψ hψ).2, hc τ u, map_smul]
end GlobalTheory.CompanionTheory.EGlue
