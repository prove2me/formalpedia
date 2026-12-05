-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.plc_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:27:06.849548+00:00
-- url     : https://prove2.me/submissions/e4ac17c1-1b3d-40dc-bc4c-f795072f66d9

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_bd.hex_17.Thm_Formalism_L2_KerInert_MMOnb_homL_le_intS
import Theorems.hex_cc.hex_34.Thm_Formalism_L2_KerInert_MMOnb_isInt_mul
import Theorems.hex_d3.hex_1b.Thm_Formalism_L2_KerInert_MMOnb_mem_stdL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution (j : Fin 4) {x : Matrix (Fin 1) (Fin 1) D.host.E}
    (hx : x ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1)) :
    plc j x ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) := by
  have key : YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) ≤
      (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2)).comap (plc (D := D) j) := by
    conv_lhs => unfold YYl
    rw [Submodule.span_le]
    rintro B ⟨a', ha', A, hA, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    have hAi := homL_le_intS (D := D) 1 1 hA
    have hmem : plc j A ∈ homL D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) := by
      apply Submodule.subset_span
      intro x hx
      rw [mem_stdL] at hx ⊢
      intro i
      change (∑ c, (plc (D := D) j A) i c * x c) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)
      refine Submodule.sum_mem _ (fun c _ => ?_)
      simp only [plc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      split_ifs
      · exact isInt_mul (hAi 0 0) (hx c)
      · simp
    have e : plc (D := D) j (a' • A) = a' • plc (D := D) j A := by
      ext a c; simp only [plc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
    rw [e]
    unfold YYl
    exact Submodule.subset_span ⟨a', ha', _, hmem, rfl⟩
  exact key hx
