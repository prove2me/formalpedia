-- Prove2me | solution 1 for GlobalTheory.HerbLen.relLen_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:20.85515+00:00
-- url     : https://prove2.me/submissions/ffd21b6c-e94a-47d6-aa34-71ed5abf16a1

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticeRelativeLengthMapIffStatement
import Definitions.hex_5e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLenChainAddStatement
import Definitions.hex_22.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeRelativeLengthOfSmulLeStatement
import Definitions.hex_05.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRelativeLengthSmulEqRankMulValuationStatement
import Definitions.hex_c6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankAddValuationIntegerSubmoduleEqFinrankSpanStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructureStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandLengthIdentitiesOfRelativeLength
import Theorems.hex_b2.hex_ef.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_mem_addValuationIntegerRing_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbLen
namespace GlobalTheory.HerbLen
theorem _root_.solution {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : Type}
    [AddCommGroup M] [Module (Int0 v) M] {X' X : Submodule (Int0 v) M} {r : ℝ}
    (h : RelLen v X' X r) : 0 ≤ r := by
  obtain ⟨n, b, b', A, -, hr⟩ := h
  have h0 : (0 : WithTop ℝ) ≤ v (A.det : C) := (mem_addValuationIntegerRing_iff v _).1 A.det.2
  rw [hr] at h0
  exact_mod_cast h0
end GlobalTheory.HerbLen
