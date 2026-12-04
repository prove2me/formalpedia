-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_root_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:52:07.102461+00:00
-- url     : https://prove2.me/submissions/8f6db7a7-99c6-48fe-af10-baba79c9eca0

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {Q : ℚ_[p][X]} (hQ : Q.Monic) {z : 𝔹} (hz : aeval z Q = 0) :
    ∃ r ∈ (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots, z = algClToBdR p r := by
  set Q' := Q.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hQ' : Q'.Monic := hQ.map _
  have hsplit : Q'.Splits := IsAlgClosed.splits Q'
  have hprod := hsplit.eq_prod_roots_of_monic hQ'
  have h1 : Q'.eval₂ (algClToBdR p : PadicAlgCl p →+* 𝔹) z = 0 := by
    rw [Polynomial.eval₂_map, ← hz, aeval_def]
    congr 1
    exact (algClToBdR p).comp_algebraMap
  rw [hprod, Polynomial.eval₂_multiset_prod, Multiset.map_map] at h1
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
  simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C] at hr0
  exact ⟨r, hr, sub_eq_zero.1 hr0⟩
end GroundTheory.PAdicHodge.ACris
