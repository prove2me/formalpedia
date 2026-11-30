-- Prove2me | Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:57:41.105056+00:00
-- url     : https://prove2.me/theorems/0369e978-37f1-42cc-98f2-caf202cceae7
-- title:
--   PSegre Sheet Form Compare
-- statement:
--   Definitions and structural lemmas for PSegre Sheet Form Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
namespace SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (ι) in

def nk (k : K) : ℕ := Fintype.card (ι k) - 1
open Classical in

def eK (jj : (k : K) → ι k) (k : K) : {j : ι k // j ≠ jj k} ≃ Fin (nk ι k) :=
  Fintype.equivFinOfCardEq (by simp [nk, Fintype.card_subtype_compl])
variable (ι) in

def NN : ℕ := Fintype.card (Σ k, Fin (nk ι k))
variable (ι) in

def eS : (Σ k, Fin (nk ι k)) ≃ Fin (NN ι) := Fintype.equivFin _
variable (ι) in

def blk (k : K) : (Fin (NN ι) → ℂ) →L[ℂ] (Fin (nk ι k) → ℂ) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (eS ι ⟨k, r⟩)
open Classical in

def ins (jj : (k : K) → ι k) (t : Fin (NN ι) → ℂ) : (Σ k, ι k) → ℂ :=
  fun p => if h : p.2 = jj p.1 then 1 else t (eS ι ⟨p.1, eK jj p.1 ⟨p.2, h⟩⟩)
def pt (jj : (k : K) → ι k) (a : Fin (NN ι)) : Σ k, ι k :=
  ⟨((eS ι).symm a).1, ((eK jj _).symm ((eS ι).symm a).2).1⟩
def nrm (jj : (k : K) → ι k) (w : (Σ k, ι k) → ℂ) : Fin (NN ι) → ℂ :=
  fun a => w (pt jj a) / w ⟨(pt jj a).1, jj (pt jj a).1⟩
variable (ι) in

def FSG (t : Fin (NN ι) → ℂ) : ℝ := ∑ k, (1 / 2) * HilbertSamuel.ProjFS.logPot (blk ι k t)
section Chart
variable (jj : (k : K) → ι k)
end Chart
section Analysis
variable (jj : (k : K) → ι k)
end Analysis
end SegreSheetFormComparison
end
end GroundTheory.Heights₂.Heights


