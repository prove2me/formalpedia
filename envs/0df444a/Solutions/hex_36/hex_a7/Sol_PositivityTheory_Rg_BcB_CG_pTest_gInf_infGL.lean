-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_gInf_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:34.095905+00:00
-- url     : https://prove2.me/submissions/5a0c92e1-2fe3-4cc9-859d-584956b6efbb

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (y : InfinitePlace E → G n) (v : InfinitePlace E) : gInf v (infGL E n (pTestY y)) = y v := by
  have h : ∀ x : Cinf E, cV v (sInf E x) = Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v x := fun x => by
    show (infEq E).symm (infEq E x) v = x v
    rw [RingEquiv.symm_apply_apply]
  show GeneralLinearGroup.map (cV v) (cornerGL n (sInf E) (pTestY y)) = y v
  rw [map_cornerGL_of_hom (sInf E) (cV v) _ h]
  ext i j; rfl
end PositivityTheory.Rg.BcB.CG
