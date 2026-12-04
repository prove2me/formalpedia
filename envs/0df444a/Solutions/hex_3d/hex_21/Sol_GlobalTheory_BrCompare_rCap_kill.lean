-- Prove2me | solution 1 for GlobalTheory.BrCompare.rCap_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:46:03.153617+00:00
-- url     : https://prove2.me/submissions/f771c703-f088-4d63-8b5f-8a73399070be

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_ad.hex_07.Thm_GlobalTheory_BrCompare_rCap_top
import Theorems.hex_15.hex_75.Thm_Formalism_BranchingDeterminantCap_bm_kill
import Theorems.hex_2b.hex_ed.Thm_Formalism_BranchingDeterminantCap_bm_list_kills
import Theorems.hex_f2.hex_d1.Thm_Formalism_BranchingDeterminantCap_bm_sep
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_82.hex_e3.Thm_GlobalTheory_BrCompare_capelliDeterminantFirstRows_mem_bmW
import Theorems.hex_c1.hex_c2.Thm_GlobalTheory_BrCompare_rCap_comm
import Theorems.hex_07.hex_09.Thm_GlobalTheory_BrCompare_zcomp_comm_rCap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
namespace GlobalTheory.BrCompare
theorem _root_.solution {lam sg : Fin n → ℕ} (hI : Interlace (lamZ lam) (fun i => (sg i : ℤ))) (ℓ : List ℤ)
    (hℓ : ∀ u ∈ bmList lam sg, u ∈ ℓ) (G : BP K n) (hG : G ∈ bmW K n lam (∑ s, (lam s - sg s)))
    (h0 : zcomp K n (fun s => ((lam s - sg s : ℕ) : ℤ)) G = 0) : (ℓ.map (rCap K n n)).prod G = 0 :=
  bm_kill (zW n) omg (rCap K n n) (bmW K n lam (∑ s, (lam s - sg s))) (bmChi lam)
    (bmAdm lam (∑ s, (lam s - sg s))) (rCap_comm n n) (fun u β => zcomp_comm_rCap n β u) (fun u _ h => capelliDeterminantFirstRows_mem_bmW u h)
    (fun G hG β h1 h2 => rCap_top G hG β h1 h2) (bm_sep lam _) ℓ _
    (fun β h1 h2 => by
      obtain ⟨u, hu, e⟩ := bm_list_kills lam sg hI β h1 h2
      exact ⟨u, hℓ u hu, e⟩) G hG h0
end GlobalTheory.BrCompare
