-- Prove2me | solution 1 for GlobalTheory.Mem.GroupLoc.Dual.one_sub_ew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:26:29.362796+00:00
-- url     : https://prove2.me/submissions/fc76d2e9-c8d7-42c2-a2d5-eb78119e1a4e

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdeal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAt
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrame
import Definitions.hex_ed.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_47.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrame
import Definitions.hex_4b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModulo
import Definitions.hex_ea.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConj
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_Mem_GroupLoc_Dual_mul_mem_wInt
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d4.hex_c4.Thm_GlobalTheory_Mem_SymChar_hA_mem_wInt
import Theorems.hex_5b.hex_fe.Thm_GlobalTheory_Mem_SymChar_wInt_of_zmod
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GroupLoc GlobalTheory.Mem.GroupLoc.Dual
open GlobalTheory.SeeConjRead (flagV)
open Formalism.L2.SG.Pf.unitaryCongruence GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymFrame GlobalTheory.DimPartsCompare
variable {D : D7} (X : HidaSetting D)
namespace GlobalTheory.Mem.GroupLoc.Dual
theorem _root_.solution (w : HeightOneSpectrum (𝓞 D.host.E)) (k : Fin 2)
    (hg : ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ w.asIdeal) (h : EwAt X w) : 1 - X.ew ∈ wInt X w := by
  have h1 := hA_mem_wInt X w X.vectorsInLattice.2.1 (h _ X.vectorsInLattice.2.1)
  rw [hA_smul_right] at h1
  have h2 := mul_mem_wInt X w (sub_mem (one_mem _) X.ew_int) (wInt_of_zmod X k hg X.formsAtZero.1)
  have h3 := sub_mem h2 h1
  rwa [mul_add, add_sub_cancel_left, mul_one] at h3
end GlobalTheory.Mem.GroupLoc.Dual
