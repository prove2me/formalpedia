-- Prove2me | Definitions.hex_73.hex_e6.Def_GroundTheory_PAdicHodge_FWCyclotomic
-- name    : GroundTheory_PAdicHodge_FWCyclotomic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:09:54.901559+00:00
-- url     : https://prove2.me/theorems/73e67b51-cd80-5a6c-aa8f-5cf2245045e1
-- title:
--   FWCyclotomic
-- statement:
--   Definitions and structural lemmas for FWCyclotomic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FWCyclotomic.lean

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_PAdicHodge_FWCyclotomicNorm
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Definitions.hex_06.hex_76.Def_GroundTheory_PAdicHodge_PerfectoidCriterion
import Theorems.hex_f0.hex_41.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_pow_of_norm
import Theorems.hex_18.hex_3e.Thm_GroundTheory_PAdicHodge_cycl_mono
import Theorems.hex_0e.hex_80.Thm_GroundTheory_PAdicHodge_exists_mem_cycl_norm_mem_Ioo
import Theorems.hex_1e.hex_7f.Thm_GroundTheory_PAdicHodge_exists_pow_approx_cycl
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_23.hex_e5.Thm_GroundTheory_PAdicHodge_norm_natCast_prime
import Theorems.hex_27.hex_b5.Thm_GroundTheory_PAdicHodge_one_lt_p_real
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_9e.hex_68.Thm_UpperTheory_Reformulated_B_CapelliMiscellany_norm_natCast_prime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
def cyclInf : IntermediateField ℚ_[p] (PadicAlgCl p) := ⨆ n, cycl p n
theorem mem_cyclInf_iff {x : PadicAlgCl p} : x ∈ cyclInf p ↔ ∃ n, x ∈ cycl p n := by
  have hdir : Directed (· ≤ ·) (cycl p) := (cycl_mono (p := p)).directed_le
  rw [← SetLike.mem_coe, cyclInf, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion]
  rfl
def cyclComplete : Subfield ℂ_[p] :=
  ((cyclInf p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p])).topologicalClosure
theorem coe_mem_cyclComplete {n : ℕ} {x : PadicAlgCl p} (hx : x ∈ cycl p n) :
    (x : ℂ_[p]) ∈ cyclComplete p :=
  Subfield.le_topologicalClosure _ ⟨x, (mem_cyclInf_iff p).2 ⟨n, hx⟩, rfl⟩
theorem isClosed_cyclComplete : IsClosed (cyclComplete p : Set ℂ_[p]) :=
  Subfield.isClosed_topologicalClosure _
instance : CompleteSpace (cyclComplete p) := (isClosed_cyclComplete p).completeSpace_coe
theorem norm_natCast_cyclComplete : ‖(p : cyclComplete p)‖ = (p : ℝ)⁻¹ := by
  change ‖((p : cyclComplete p) : ℂ_[p])‖ = _
  rw [show ((p : cyclComplete p) : ℂ_[p]) = ((p : PadicAlgCl p) : ℂ_[p]) by simp,
    PadicComplex.norm_extends, norm_natCast_prime]
instance : NontriviallyNormedField (cyclComplete p) where
  non_trivial := ⟨(p : cyclComplete p)⁻¹, by
    rw [norm_inv, norm_natCast_cyclComplete, inv_inv]; exact one_lt_p_real⟩
instance isPerfectoidField_cyclComplete : IsPerfectoidField (cyclComplete p) p where
  complete := inferInstance
  norm_natCast_lt_one := by
    rw [norm_natCast_cyclComplete]; exact inv_lt_one_of_one_lt₀ one_lt_p_real
  exists_norm_mem_Ioo r hr := by
    obtain ⟨n, x, hx, h1, h2⟩ := exists_mem_cycl_norm_mem_Ioo (p := p) hr
    have hn : ‖(⟨(x : ℂ_[p]), coe_mem_cyclComplete p hx⟩ : cyclComplete p)‖ = ‖x‖ :=
      PadicComplex.norm_extends p x
    exact ⟨⟨x, coe_mem_cyclComplete p hx⟩, hn ▸ h1, hn ▸ h2⟩
  surjective_pow := by
    refine IsPerfectoidField.surjective_pow_of_norm p fun x hx1 => ?_
    have hx1' : ‖(x : ℂ_[p])‖ ≤ 1 := hx1
    have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
    obtain ⟨b, ⟨u, hu, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 x.2 _ hpinv
    obtain ⟨n, hun⟩ := (mem_cyclInf_iff p).1 hu
    have hdist : ‖(x : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] u‖ < (p : ℝ)⁻¹ := by
      rw [← dist_eq_norm]; exact hb
    have hu1 : ‖u‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends p u]
      have h := IsUltrametricDist.norm_add_le_max (x : ℂ_[p])
        (algebraMap (PadicAlgCl p) ℂ_[p] u - x)
      rw [add_sub_cancel] at h
      refine h.trans (max_le hx1' ?_)
      rw [norm_sub_rev]
      exact hdist.le.trans (inv_lt_one_of_one_lt₀ one_lt_p_real).le
    obtain ⟨v, hv, hv1, hvu⟩ := exists_pow_approx_cycl hun hu1
    refine ⟨⟨(v : ℂ_[p]), coe_mem_cyclComplete p hv⟩, ?_, ?_⟩
    · exact (PadicComplex.norm_extends p v).trans_le hv1
    · rw [norm_natCast_cyclComplete]
      change ‖(x : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] v ^ p‖ ≤ _
      have hsplit : (x : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] v ^ p =
          ((x : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] u) +
            algebraMap (PadicAlgCl p) ℂ_[p] (u - v ^ p) := by
        rw [map_sub, map_pow]; ring
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdist.le ?_)
      rw [← PadicComplex.coe_eq, PadicComplex.norm_extends, ← norm_natCast_prime]
      exact hvu
instance : CharZero (cyclComplete p) :=
  (RingHom.charZero_iff (cyclComplete p).subtype.injective).2 inferInstance
instance : NormedAlgebra (cyclComplete p) ℂ_[p] where
  norm_smul_le k x := by rw [Algebra.smul_def, norm_mul]; rfl
local notation "K∞" => cyclComplete p
local notation "K∞♭" => Tilt (cyclComplete p) NormedField.valuation (normInteger (cyclComplete p))
  normInteger_integers p
def absoluteGaloisGroupCyclTiltEquiv : Field.absoluteGaloisGroup K∞ ≃ₜ* Field.absoluteGaloisGroup K∞♭ :=
  absoluteGaloisGroupTiltEquiv K∞ p
def cyclGaloisTiltEquiv :
    (algebraicClosure K∞ ℂ_[p] ≃ₐ[K∞] algebraicClosure K∞ ℂ_[p]) ≃ₜ*
      (algebraicClosure K∞♭ (Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p) ≃ₐ[K∞♭]
        algebraicClosure K∞♭ (Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p)) :=
  galoisTiltEquiv K∞ ℂ_[p] p
end GroundTheory.PAdicHodge


