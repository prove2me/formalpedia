-- Prove2me | solution 1 for Formalism.L2.Ker.Cong1.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:25:27.182153+00:00
-- url     : https://prove2.me/submissions/76d6c35c-5540-4b8a-bd5e-731d5c17a602

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Ker
namespace Cong1
theorem _root_.solution {n : ℕ} {f : Sp E n ≃ₗ[E] Sp E n} (h : Cong1 P f) : Cong1 P f.symm := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have := h.1 (f.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · have h1 : f.symm x ∈ stdAt E n P := by
      have := h.1 (f.symm x)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this.1 hx
    have := h.2 _ h1
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
end Cong1
end Formalism.L2.Ker
