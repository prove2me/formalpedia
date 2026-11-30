-- Prove2me | solution 1 for GlobalTheory.K4.TopUnits.isTopUnit_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:55:10.58182+00:00
-- url     : https://prove2.me/submissions/0f9f7843-7ce7-4874-afbd-84ee86ee0f3d

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruenceStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTowerStatement
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Theorems.hex_88.hex_9f.Thm_GlobalTheory_K4_TopUnits_mem_ringOfIntegers_of_hol
import Theorems.hex_a0.hex_e9.Thm_GlobalTheory_K4_TopUnits_siegel_hol
import Theorems.hex_63.hex_32.Thm_GlobalTheory_K4_isPrimitiveRoot_eOm
import Theorems.hex_4f.hex_5e.Thm_GlobalTheory_K4_mem_mdl_iff
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_0c.hex_70.Thm_GlobalTheory_KZ_SiegelMem_admissible_act_SL2
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_KZ_SiegelModel_sl_siegel
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_Sieg_admissible_act_SL2
import Theorems.hex_7a.hex_00.Thm_GlobalTheory_T_galois_action_siegelUnitInTower
import Theorems.hex_50.hex_e8.Thm_GlobalTheory_T_siegelUnitInTower_ne_zero
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_T_siegel_invariant_principal_congruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopUnits
open GlobalTheory.KZ GlobalTheory.Sieg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.TopUnits
theorem _root_.solution [IsAlgClosure ℚ Ω] (X : Tower Ω ε) {c M a b : ℕ} (ha : a < M)
    (hy : admitted c ![(a : ℚ) / M, (b : ℚ) / M]) : IsTopUnit X M (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) ha
  have hL : siegel X c ![(a : ℚ) / M, (b : ℚ) / M] ∈ topL X M :=
    (mem_lev_iff X _ _).2 (GlobalTheory.T.siegel_invariant_principal_congruence Ω ε X c _ M hy hM ⟨a, b, by simp, by simp⟩)
  have hconj : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) = _ :=
    fun γ => SiegelSL.sl_siegel Ω ε X c _ γ hy
  refine ⟨GlobalTheory.T.siegelUnitInTower_ne_zero Ω ε X c _ hy, (mem_mdl_iff X _ _ _).2 ⟨hL, fun s hs => ?_⟩, hL, ?_, ?_⟩
  · have h := GlobalTheory.T.galois_action_siegelUnitInTower Ω ε X c M a b 1 s hM ha
      (by rw [Nat.cast_one]; exact (mem_fixMu_iff s).1 hs _ (isPrimitiveRoot_eOm ε hM.ne').pow_eq_one) hy
      (by rw [one_mul]; exact hy)
    rwa [one_mul] at h
  · exact mem_ringOfIntegers_of_hol X hM.ne' hL fun γ => by
      rw [hconj]; exact (siegel_hol X (SiegelMem.admissible_act_SL2 hy γ)).1
  · exact mem_ringOfIntegers_of_hol X hM.ne' (inv_mem hL) fun γ => by
      rw [map_inv₀, hconj]; exact (siegel_hol X (SiegelMem.admissible_act_SL2 hy γ)).2
end GlobalTheory.K4.TopUnits
