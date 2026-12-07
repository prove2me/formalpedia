-- Prove2me | solution 1 for GlobalTheory.LeviHC.CapAlg.stab_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:07.12229+00:00
-- url     : https://prove2.me/submissions/4ee22a06-956d-4a7d-b91b-e907c0dbde70

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
import Definitions.hex_9a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAdjoinStatement
import Definitions.hex_b1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocks
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_LeviHC_MidBlock_comm_qdet
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.CapAlg
open GlobalTheory.LeviHC.MidBlock (stab mem_stab comm_qdet qdet_map)
namespace GlobalTheory.LeviHC.CapAlg
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {K : Submodule ℂ M} {T : Module.End ℂ M}
    (hT : ∀ x ∈ K, T x ∈ K) (p : Polynomial ℂ) : ∀ x ∈ K, Polynomial.aeval T p x ∈ K := by
  have h : Polynomial.aeval T p ∈ stab K :=
    Algebra.adjoin_le (s := {T}) (by rintro _ rfl; exact mem_stab.2 hT) (Polynomial.aeval_mem_adjoin_singleton ℂ T)
  exact mem_stab.1 h
end GlobalTheory.LeviHC.CapAlg
