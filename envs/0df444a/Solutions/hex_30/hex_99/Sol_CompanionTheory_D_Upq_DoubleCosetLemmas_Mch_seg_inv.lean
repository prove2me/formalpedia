-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.seg_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:43.975192+00:00
-- url     : https://prove2.me/submissions/b41968aa-f38b-434a-a14e-2db2fcd8544b

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_33.hex_30.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_npowU_add
import Theorems.hex_38.hex_34.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_npowU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution (t : ℕ) : (seg v 1 t).map (·⁻¹) = seg v 1 t := by
  simp only [seg, one_mul, Multiset.map_map, Function.comp_def]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.range t).nodup (Finset.range t).nodup
    (fun i _ => t - 1 - i) (fun i hi => ?_) (fun i hi j hj e => ?_)
    (fun j hj => ⟨t - 1 - j, ?_, ?_⟩) fun i hi => ?_
  · have := Finset.mem_range.1 hi; exact Finset.mem_range.2 (by omega)
  · have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj; omega
  · have := Finset.mem_range.1 hj; exact Finset.mem_range.2 (by omega)
  · have := Finset.mem_range.1 hj; omega
  · have h : i + 1 ≤ t := Finset.mem_range.1 hi
    rw [inv_eq_iff_mul_eq_one, ← npowU_add, ← npowU_zero (v := v)]
    congr 1
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
