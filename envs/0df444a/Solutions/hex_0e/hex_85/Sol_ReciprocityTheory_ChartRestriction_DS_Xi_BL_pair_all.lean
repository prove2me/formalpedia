-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.pair_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:02:50.03897+00:00
-- url     : https://prove2.me/submissions/2845d858-a033-40a4-99a5-3320b41be7d3

import Definitions.hex_c2.hex_97.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermitianFormLiftVecFirstVector
import Definitions.hex_81.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermExpand
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_conj
import Theorems.hex_59.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_wp_val
import Theorems.hex_de.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_phi_w
import Theorems.hex_0f.hex_52.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Xi_BL_phi__w_c26cf147df6e
import Theorems.hex_f4.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_w_l
import Theorems.hex_f9.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_w_r
import Theorems.hex_37.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_conjT
import Theorems.hex_6e.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_mul
import Theorems.hex_c2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_phi_iso
import Theorems.hex_96.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_phi_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace BL
section ex
variable (k n : ℕ)
private theorem herm_Hpk_mulVec_Hpk_mulVec (x y : Fin (2 * n + k + 1) → ℂ) :
    herm (Hpk k n) (Hpk k n *ᵥ x) (Hpk k n *ᵥ y) = herm (Hpk k n) x y := by
  unfold herm
  rw [mulVec_mulVec, hpk_mul, one_mulVec, Matrix.star_mulVec, hpk_conjT, dotProduct_mulVec]
end ex
end BL
end ReciprocityTheory.ChartRestriction.DS.Xi
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.BL
variable (k n : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Xi.BL
theorem _root_.solution (hk : 1 ≤ k) (c d : Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (k - 1))) :
    herm (Hpk k n) (Phv k n d) (Psv k n c) = if c = d then 1 else 0 := by
  have hφ' : ∀ a, phiV' k n a = Hpk k n *ᵥ phiV k n a := fun _ => rfl
  rcases c with b | b | i <;> rcases d with a | a | j <;>
    simp only [Phv, Psv, Sum.elim_inl, Sum.elim_inr]
  · rw [← herm_conj (Hpk k n) (hpk_conjT k n) (phiV k n b) (phiV' k n a), phi_pair k n hk]
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  · rw [phi_iso k n hk]; simp
  · rw [herm_w_l, phi_w]; simp
  · rw [hφ', hφ', herm_Hpk_mulVec_Hpk_mulVec, phi_iso k n hk]; simp
  · rw [phi_pair k n hk]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [herm_w_l, phi'_w]; simp
  · rw [herm_w_r, phi'_w]; simp
  · rw [herm_w_r, phi_w]; simp
  · rw [herm_w_l]
    simp only [wv, bvec, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : wp k n j ≠ wp k n i := by
        intro he
        apply h
        ext
        have := congrArg Fin.val he
        rw [wp_val, wp_val] at this
        omega
      simp [hne, h]
end ReciprocityTheory.ChartRestriction.DS.Xi.BL
