-- Prove2me | solution 1 for GlobalTheory.LatClass.step_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T12:05:26.052742+00:00
-- url     : https://prove2.me/submissions/05a9e380-89d6-44a6-a398-c6ab693c4983

import Mathlib
import Definitions.hex_d0.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NormalRepresentationLattice
import Definitions.hex_0a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZpowMulMemPow
import Definitions.hex_98.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeBounds
import Theorems.hex_83.hex_22.Thm_GlobalTheory_LatClass_bounds
import Theorems.hex_8a.hex_c8.Thm_GlobalTheory_LatClass_first_mem
import Theorems.hex_b7.hex_db.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NormalRepresentationLattice_nfBasis_one
import Theorems.hex_21.hex_06.Thm_GlobalTheory_LatClass_N_fix
import Theorems.hex_84.hex_35.Thm_GlobalTheory_LatClass_embX_mul_nf
import Theorems.hex_79.hex_b6.Thm_GlobalTheory_LatClass_latOf_mul_congr
import Theorems.hex_36.hex_34.Thm_GlobalTheory_LatClass_mem_nf
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_LatClass_mem_pow_zero
import Theorems.hex_d7.hex_58.Thm_GlobalTheory_LatClass_smul_mem_lat
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_LatClass_topCoord_R
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_LatClass_topCoord_nf
import Theorems.hex_91.hex_68.Thm_GlobalTheory_LatClass_zpow_mem_pow
import Theorems.hex_78.hex_e4.Thm_GlobalTheory_StepData_mem_latOf_one
import Theorems.hex_ad.hex_05.Thm_GlobalTheory_StepData_mulVec_mem_latOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.NormalRepresentationLattice
open GlobalTheory GlobalTheory.LatClass
variable {k : Type} [Field k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
  {ϖ : kˣ} {ψ : AddChar k Circle} {ν : Measure k}
namespace GlobalTheory.LatClass
theorem _root_.solution (H : NormalFormModN k) (hϖ : valuation k (ϖ : k) = uniformizer k) (hψ : HasConductor ψ 1)
    [ν.IsAddHaarMeasure] {j : ℕ} {e' : Fin (c + 1 + 1) → ℤ} {z' : n' → k}
    (he' : ∀ i, -(j : ℤ) ≤ e' i ∧ e' i ≤ 0) (hz' : ∀ i, z' i ∈ 𝒪[k]) {h : GL (n ⊕ Fin (c + 1)) k}
    {Ψ : Matrix (n ⊕ Fin (c + 1)) (n' ⊕ Fin (c + 1 + 1)) k → ℂ}
    (hs : ∀ x, Ψ x ≠ 0 → MapsLat x (latOf (nfBasis ϖ 1 e' z')) (latOf h))
    (hp : ∀ x y, MapsLat y (latOf (nfBasis ϖ 1 e' z')) (latOf h) → Ψ (x + (ϖ : k) • y) = Ψ x)
    {x₀ : Matrix n n' k} (h0 : opE ψ ν 1 Ψ x₀ ≠ 0) :
    ∃ r ∈ R k n (c + 1) 1, ∃ (e : Fin (c + 1) → ℤ) (z : n → k),
      (∀ i, -((j + 1 : ℕ) : ℤ) ≤ e i ∧ e i ≤ 0) ∧ (∀ i, z i ∈ 𝒪[k]) ∧
        latOf (r * h) = latOf (normalBasis ϖ e z) := by
  obtain ⟨u, hu, g, e, z, hl, hm⟩ := H ϖ hϖ n (c + 1) h
  have ht : ∀ i, topCoord (latOf h) i = powInt ϖ (e i) := fun i => by
    rw [← topCoord_R (Subgroup.mem_sup_right hu) h i, hl, topCoord_nf]
  refine ⟨embX _ g⁻¹ * u, mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right hu), e,
    (g⁻¹).val *ᵥ z, fun i => ?_, ?_, ?_⟩
  · have := bounds hϖ hψ hs hp h0 i (ht i)
    have := he' i.succ
    have := he' i.castSucc
    push_cast
    omega
  · obtain ⟨h1, h2⟩ := first_mem hϖ hs h0
    have h3 := (hm _).1 (h2 z' (mem_latOf_one.2 hz'))
    rw [← mulVec_mem_latOf u, N_fix hu _ (fun l hl => by simp [Fin.ext_iff, hl.ne']), hl] at h1
    have h4 := smul_mem_lat (t := (ϖ : k) ^ (-e' 0))
      (mem_pow_zero.1 ((zpow_mem_pow hϖ).2 (by have := he' 0; omega))) (mem_nf.1 h1).1
    have h5 := sub_mem h3 h4
    change z ∈ latOf g
    convert h5 using 1
    have : (ϖ : k) ^ e' 0 ≠ 0 := zpow_ne_zero _ ϖ.ne_zero
    ext r
    simp
    field_simp
    ring
  · rw [mul_assoc, latOf_mul_congr _ hl, embX_mul_nf, inv_mul_cancel, nfBasis_one]
end GlobalTheory.LatClass
