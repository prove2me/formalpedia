-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.smul_mem_preLat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:35:45.584545+00:00
-- url     : https://prove2.me/submissions/83e8fb00-199c-463f-9cce-d8d805bd6ba4

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_3e.hex_77.Thm_GlobalTheory_LowerHeckeCount_ko_mulVec_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_LowerHecke_mem_mLat
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_LowerHecke_mem_preLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
namespace GlobalTheory.LowerHeckeCount
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) {s : Finset D} {g : GL D k}
    (hg : ∃ κ ∈ KO k D, ∃ κ' ∈ KO k D, g = κ * torusElt k D ϖ (indic s) * κ') (u : D → k) (hu : u ∈ mLat k D) :
    (ϖ : k) • u ∈ preLat (g⁻¹).1 := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := hg
  have hlt : valuation k (ϖ : k) < 1 := hϖ ▸ uniformizer_lt_one
  have ht : (torusElt k D ϖ (indic s))⁻¹ = torusElt k D ϖ (-indic s) := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, val_torusElt, val_torusElt, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ (Units.ne_zero ϖ)]; simp
  have e : (κ * torusElt k D ϖ (indic s) * κ')⁻¹ = κ'⁻¹ * torusElt k D ϖ (-indic s) * κ⁻¹ := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ht, mul_assoc]
  rw [mem_preLat, e, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul]
  refine ko_mulVec_mem κ'⁻¹ (inv_mem hκ') _ ?_
  have hw := mem_mLat.1 (ko_mulVec_mem κ⁻¹ (inv_mem hκ) u hu)
  rw [mem_mLat]
  intro i
  rw [val_torusElt, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  by_cases hi : i ∈ s
  · have : indic s i = 1 := by unfold indic; simp [hi]
    rw [this, _root_.zpow_neg_one, inv_mul_cancel_left₀ (Units.ne_zero ϖ)]
    exact hw i
  · have : indic s i = 0 := by unfold indic; simp [hi]
    rw [this, neg_zero, zpow_zero, one_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hlt.le) (hw i)
end GlobalTheory.LowerHeckeCount
