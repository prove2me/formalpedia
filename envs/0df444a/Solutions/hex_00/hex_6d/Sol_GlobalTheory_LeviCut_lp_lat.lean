-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_lat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:14:35.863088+00:00
-- url     : https://prove2.me/submissions/11fdafe9-9bdd-44a9-aaa7-e81631f81c7c

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LeviCut_lpHw_pos
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_39.hex_93.Thm_GlobalTheory_LeviCut_lp_ten_int
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem solution (hLat : ResLat) (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) (c₁ c₂ : ℕ)
    (hc₁ : ∀ x ∈ dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i)), (c₁ : ℤ) • x ∈ weyl ℤ p p le_rfl (fun i => ν (Fin.castAdd q i)))
    (hc₂ : ∀ x ∈ dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j)), (c₂ : ℤ) • x ∈ weyl ℤ q q le_rfl (fun j => ν (Fin.natAdd p j)))
    (x : dualWeyl ℚ (p + q) (p + q) ν) (hx : x ∈ latV (p + q) ν (dualWeyl ℤ (p + q) (p + q) ν)) :
    ((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x ∈ latV (p + q) ν (weyl ℤ (p + q) (p + q) le_rfl ν) := by
  rw [latV, Submodule.mem_comap] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  rw [GlobalTheory.StdDual.weylEqDualNabla (p + q) (p + q) le_rfl ν hν]
  refine ⟨(((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x).2, fun Q hQ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hQ
  have hgQ : intQ (p + q) (p + q) g ∈ dualWeyl ℚ (p + q) (p + q) ν :=
    dualWeylMap ℤ ℚ (Int.castRingHom ℚ) (p + q) (p + q) ν g hg
  obtain ⟨z, hz⟩ := lp_ten_int p q ν hν c₁ c₂ hc₁ hc₂ _ _ (hLat p q ν g hg) (hLat p q ν f hf)
  refine ⟨z, ?_⟩
  have hK : lpK p q ν *
      (fockQ (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) *
        fockQ (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))) (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j)))) =
      fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) := by
    have h1 := (lpHw_pos (fun i => ν (Fin.castAdd q i))).ne'
    have h2 := (lpHw_pos (fun j => ν (Fin.natAdd p j))).ne'
    rw [lpK]; field_simp
  have hs := lpT_spec p q ν ⟨intQ (p + q) (p + q) g, hgQ⟩ x
  rw [lpBeta_apply] at hs
  change fockQ (intQ (p + q) (p + q) g) (lpT p q ν x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) =
    lpK p q ν * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g)) (resT ℚ p q (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)) at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hfx
  rw [← hfx] at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype, Submodule.coe_smul_of_tower]
  rw [← Int.cast_smul_eq_zsmul ℚ, Formalism.CohomologicalDescent.LR.fock_smul_left, Formalism.CohomologicalDescent.LR.fock_symm, hs, ← hK]
  calc (((c₁ * c₂ : ℕ) : ℤ) : ℚ) * (lpK p q ν * lpTen p q _ _)
      = lpK p q ν * (((c₁ * c₂ : ℕ) : ℚ) * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g))
          (resT ℚ p q (intQ (p + q) (p + q) f))) := by push_cast; ring
    _ = _ := by rw [hz]; ring
