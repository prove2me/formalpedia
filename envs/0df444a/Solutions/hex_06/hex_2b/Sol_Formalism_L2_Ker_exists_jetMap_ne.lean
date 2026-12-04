-- Prove2me | solution 1 for Formalism.L2.Ker.exists_jetMap_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:56.055194+00:00
-- url     : https://prove2.me/submissions/cae9a6c8-7251-41fd-a22b-277081052ac4

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_0f.hex_61.Thm_Formalism_L2_Ker_subD_injective
import Theorems.hex_59.hex_be.Thm_Formalism_L2_Ker_frDet_ne_zero
import Theorems.hex_0e.hex_73.Thm_Formalism_L2_Ker_exists_jetLin_ne
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (hab : a ≤ b) (n : ι → ℕ) (P : Pol K ι a) (hP : P ≠ 0) : ∃ J : (DVar ι a b →₀ ℕ) → K, jetMap J n P ≠ 0 := by
  have h1 : P * ∏ τ, frDet K a τ ^ n τ ≠ 0 :=
    mul_ne_zero hP (Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (frDet_ne_zero τ))
  have h2 : subD K ι a b (P * ∏ τ, frDet K a τ ^ n τ) ≠ 0 := fun h => h1 (subD_injective hab (h.trans (map_zero _).symm))
  obtain ⟨J, hJ⟩ := exists_jetLin_ne _ h2
  exact ⟨J, hJ⟩
end Formalism.L2.Ker
