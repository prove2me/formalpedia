-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_eq__Q_of_cyc_04841553a64c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:47.7514+00:00
-- url     : https://prove2.me/submissions/ab67e85c-fd26-42f7-bc00-9f6e953d1224

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
import Theorems.hex_82.hex_c5.Thm_P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2
import Theorems.hex_5c.hex_cf.Thm_Formalism_L2_LocGap_Gal_eq_of_norm_sub_le
import Theorems.hex_cf.hex_f6.Thm_P2M_Formalism_L2_LocGap_Gal__Q_coe_017e37cbeac0
import Theorems.hex_24.hex_0c.Thm_P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (χ' : GQ l →* ℚ_[l]ˣ)
    (h : ∀ (g : GQ l) (m : ℕ) (ζ : Om l), ζ ^ (l ^ m) = 1 →
      ∃ a : ℕ, ‖(χ' g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a) :
    χ' = χQ l := by
  refine MonoidHom.ext fun g => Units.ext ?_
  apply eq_of_norm_sub_le
  intro m
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hz := ζQ_primitive l m
  obtain ⟨a, ha, hga⟩ := h g m (ζQ l m) hz.pow_eq_one
  have h1 := norm_χZ_sub_le g m a (fun z hz' => by
    obtain ⟨b, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hz'
    rw [map_pow, hga, ← pow_mul, ← pow_mul, mul_comm])
  have h2 : ‖(χQ l g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by
    rw [χQ_coe]
    rw [PadicInt.norm_def] at h1
    push_cast at h1
    exact h1
  have h3 : (χ' g : ℚ_[l]) - (χQ l g : ℚ_[l]) =
      ((χ' g : ℚ_[l]) - (a : ℚ_[l])) - ((χQ l g : ℚ_[l]) - (a : ℚ_[l])) := by ring
  rw [h3, sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans ?_
  rw [norm_neg]
  exact max_le ha h2
end Formalism.L2.LocGap.Gal
