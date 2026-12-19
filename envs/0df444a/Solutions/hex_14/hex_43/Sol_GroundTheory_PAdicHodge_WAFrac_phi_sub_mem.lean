-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.phi_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:25.592319+00:00
-- url     : https://prove2.me/submissions/66f925c2-23b6-4bd1-99ea-08b26e8af2f1

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_ee.hex_75.Thm_GroundTheory_PAdicHodge_ACris_phi_of
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
omit h hs hσ hσ1
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {a : ACris ℂ_[p] p} {c : ACrisZero ℂ_[p] p} {N : ℕ}
    (hc : a - algebraMap _ (ACris ℂ_[p] p) c ∈ Ideal.span {(p : ACris ℂ_[p] p) ^ N}) :
    phi ℂ_[p] p a - algebraMap _ (ACris ℂ_[p] p) (phiZero ℂ_[p] p c) ∈
      Ideal.span {(p : ACris ℂ_[p] p) ^ N} := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hc
  refine Ideal.mem_span_singleton'.2 ⟨phi ℂ_[p] p d, ?_⟩
  have e : algebraMap _ (ACris ℂ_[p] p) (phiZero ℂ_[p] p c) = phi ℂ_[p] p (algebraMap _ (ACris ℂ_[p] p) c) := by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply, phi_of]
  rw [e, ← map_sub, ← hd, map_mul, map_pow, map_natCast]
end GroundTheory.PAdicHodge.WAFrac
