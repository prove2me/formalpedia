-- Prove2me | solution 1 for GlobalTheory.FrobRoots.thetaK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:23.589077+00:00
-- url     : https://prove2.me/submissions/bdfc12f6-65d3-4546-895f-f8a2c039d95f

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
import Theorems.hex_53.hex_f3.Thm_GlobalTheory_FrobRoots_root_step
import Theorems.hex_48.hex_6f.Thm_GlobalTheory_FrobRoots_pow_pow_eq
import Theorems.hex_a9.hex_5f.Thm_GlobalTheory_FrobRoots_sub_mem_pow
import Theorems.hex_6e.hex_45.Thm_GlobalTheory_FrobRoots_eq_of_forall_mem_pow
import Theorems.hex_59.hex_a4.Thm_GlobalTheory_FrobRoots_sub_mem_of_root
import Theorems.hex_a6.hex_d5.Thm_GlobalTheory_AinfK_dvd_thetaK_sub
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_AinfK_red_frobq
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_64.hex_de.Thm_GlobalTheory_LTTilt_natCast_mem_span_intToOC
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal
namespace GlobalTheory.FrobRoots
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π → ∀ (v : ℕ → OC l) (ω : ℕ → AK K),
    (∀ n, intToOC K π * v (n + 1) + v (n + 1) ^ l ^ fK K = v n) →
    GlobalTheory.LTTilt.IsTiltOf (fK K) (intToOC K π) (red K (ω 0)) v → (∀ n, frobq K (ω (n + 1)) = ω n) →
    frobq K (ω 0) = inO K π * ω 0 + ω 0 ^ l ^ fK K → ∀ n, thetaK K (ω n) = v n := by
  intro l _ K π hπ v ω hv hx hω h0
  have hF : ∀ n, inO K π * ω (n + 1) + ω (n + 1) ^ l ^ fK K = ω n :=
    root_step (frobq K).toRingHom (frobq_bijective K).1 (inO K π) (frobq_inO K π) _ ω hω h0
  have hu : ∀ n, intToOC K π * thetaK K (ω (n + 1)) + thetaK K (ω (n + 1)) ^ l ^ fK K = thetaK K (ω n) := by
    intro n
    have := congrArg (thetaK K) (hF n)
    rwa [map_add, map_mul, map_pow, thetaK_inO] at this
  have hr : ∀ n, red K (ω n) ^ (l ^ (fK K * n)) = red K (ω 0) := by
    intro n
    rw [pow_mul]
    exact pow_pow_eq (l ^ fK K) (fun n => red K (ω n))
      (fun n => (red_frobq (ω (n + 1))).symm.trans (congrArg (red K) (hω n))) n
  have hlP := GlobalTheory.LTTilt.natCast_mem_span_intToOC K hπ
  have h1 : ∀ n, thetaK K (ω n) - v n ∈ span {intToOC K π} := fun n =>
    (hx n).elim fun a ha => sub_mem_of_root hlP (hr n) ha.1 ha.2 (dvd_thetaK_sub hπ (ω n))
  exact fun n => eq_of_forall_mem_pow (GlobalTheory.LTTilt.not_isUnit_intToOC K hπ) fun k =>
    sub_mem_pow _ hlP (Ideal.mem_span_singleton_self _) (Nat.pos_of_ne_zero (NeZero.ne (fK K)))
      (u := fun n => thetaK K (ω n)) hu hv h1 k n
end GlobalTheory.FrobRoots
