-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loc_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:22.334577+00:00
-- url     : https://prove2.me/submissions/1957ace8-48ab-4e6a-a318-702f0f39f205

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
import Theorems.hex_98.hex_11.Thm_Formalism_MainNotions_BridgeLemma_modPt_ptApp
import Theorems.hex_cb.hex_57.Thm_Formalism_MainNotions_BridgeLemma_tModInv_sub
import Theorems.hex_91.hex_53.Thm_Formalism_FourierDecayAlt_P_A5x5_modK_pos
import Theorems.hex_a9.hex_8e.Thm_Formalism_MainNotions_BridgeLemma_tMod_mul_tModInv
import Theorems.hex_c0.hex_46.Thm_Formalism_MainNotions_LocalModelPeriodLattices_R_top
import Theorems.hex_1e.hex_f3.Thm_Formalism_MainNotions_LocalModelPeriodLattices_modK_of_OK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h1 : adm1 D) (m s : ℕ) (hs : 1 ≤ s) (hne : ¬ (m + s = D.R.rS + 1 ∧ s = 1))
    (T T' : ℕ) (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0) (p : PlF D)
    (hloc : locK M δ T T' p (m + s) (ptApp h t ht s hs) (ptApp h' t' ht' s hs) ≠ 0) :
    tModInv δ p (nu D.R.rS (m + 1) (m + s)) s (t⁻¹ - t'⁻¹) ∈ (M p).R := by
  unfold locK at hloc
  split at hloc
  · rename_i a b ha hb
    obtain ⟨a0, τ, hτ, rfl⟩ := modPt_ptApp δ T T' p h t ht s hs a ha
    obtain ⟨b0, τ', hτ', rfl⟩ := modPt_ptApp δ T T' p h' t' ht' s hs b hb
    have hidx : m + 1 + s - 1 = m + s := by omega
    have hblk : ∀ y : D.host.E, blkTop δ T T' p (m + 1) s y = tMod δ p (nu D.R.rS (m + 1) (m + s)) s y := by
      intro y
      unfold blkTop blkMod
      rw [hidx, if_neg hne, if_neg hne, sub_zero]
    rw [hblk] at hτ hτ'
    have hδ := (hA p).2.1
    have e1 : ((τ⁻¹ : ((D.s.atP p).Ep)ˣ) : (D.s.atP p).Ep) = tModInv δ p (nu D.R.rS (m + 1) (m + s)) s t⁻¹ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hτ]; exact tMod_mul_tModInv δ p hδ _ s t ht)
    have e2 : ((τ'⁻¹ : ((D.s.atP p).Ep)ˣ) : (D.s.atP p).Ep) = tModInv δ p (nu D.R.rS (m + 1) (m + s)) s t'⁻¹ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hτ']; exact tMod_mul_tModInv δ p hδ _ s t' ht')
    by_contra hnot
    rw [tModInv_sub, ← e1, ← e2] at hnot
    have hN := (h1 (D.s.atP p).Fp (D.s.atP p).Ep (M p) (hA p).1).1 m ⟨s, hs⟩ τ τ' a0 b0 hnot
    unfold Loc.Model.Ns at hN
    rcases mul_eq_zero.1 hN with h0 | h0
    · have hOK := (hA p).1
      have := top_of_OK (M p) hOK
      have hpos : 0 < (M p).modK ((τ : (D.s.atP p).Ep) * τ') := by
        have := modK_of_OK (M p) hOK (τ * τ')
        rw [Units.val_mul] at this
        rw [this, ← Units.val_mul]
        exact Formalism.FourierDecayAlt.P.A5x5.modK_pos (R_top (M p) hOK).1 (R_top (M p) hOK).2.1 (τ * τ')
      exact (pow_ne_zero _ hpos.ne') (by exact_mod_cast h0)
    · exact hloc h0
  · exact absurd rfl hloc
end Formalism.MainNotions.BridgeLemma
