-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.ppow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:04.368459+00:00
-- url     : https://prove2.me/submissions/768ebed2-a04c-4606-b108-de4904d3e50d

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_63.hex_d1.Thm_GlobalTheory_EisM_HeckeRel_eig_at
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_EisM_HeckeRel_pow_rec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution (h : Prim k N χ g) {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) (r : ℕ) :
    g (p ^ r * n) = g (p ^ r) * g n := by
  by_cases hpN : p ∣ N
  · rcases r with _ | r
    · simp [h.one]
    · have h1 : g (p ^ (r + 1) * n) = 0 := h.zero _ (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero r)) n) hpN)
      have h2 : g (p ^ (r + 1)) = 0 := h.zero _ (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        (dvd_pow_self p (Nat.succ_ne_zero r)) hpN)
      rw [h1, h2, zero_mul]
  · suffices H : ∀ r, g (p ^ r * n) = g (p ^ r) * g n ∧ g (p ^ (r + 1) * n) = g (p ^ (r + 1)) * g n from (H r).1
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [h.one], ?_⟩
      rw [zero_add, pow_one, eig_at h hp hpN n, if_neg hn, mul_zero, sub_zero]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have hd : p ∣ p ^ (r + 1) * n := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero r)) n
      have e := eig_at h hp hpN (p ^ (r + 1) * n)
      have hq : p ^ (r + 1) * n / p = p ^ r * n := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have hy : p ^ (r + 1 + 1) * n = p * (p ^ (r + 1) * n) := by ring
      rw [if_pos hd, hq] at e
      rw [hy, e, pow_rec h hp hpN r, ih.1, ih.2]
      ring
end GlobalTheory.EisM.HeckeRel
