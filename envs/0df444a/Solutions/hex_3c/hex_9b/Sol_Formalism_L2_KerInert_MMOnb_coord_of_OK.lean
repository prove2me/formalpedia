-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.coord_of_OK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:23.878763+00:00
-- url     : https://prove2.me/submissions/d1051ca8-fcfd-4564-aeae-a388992c3302

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_fd.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_embedding_sqrt_neg_d
import Theorems.hex_f5.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_s_sq
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_46.hex_0d.Thm_Formalism_L2_KerInert_MMOnb_bE_isIntegral
import Theorems.hex_ab.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_int_of_isIntegral
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)
private theorem portHelper02d603570b0f : D.host.conj (D.host.sqd) = -D.host.sqd := by
  apply D.host.φ₀.injective
  rw [CU.emb_conj, map_neg, CS.embedding_sqrt_neg_d, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0
end
end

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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits

theorem solution (D : D7) (w : 𝓞 D.host.K) (a b' : ℚ)
    (hw : (((w : D.host.K)) : D.host.E) = (a : D.host.E) + (b' : D.host.E) * D.host.sqd) :
    (∃ z : ℤ, 2 * a = z) ∧ (∃ z : ℤ, 2 * D.host.d * b' = z) := by
  have hI : IsIntegral ℤ (((w : D.host.K)) : D.host.E) := by
    have h0 : IsIntegral ℤ (w : D.host.K) := w.2
    exact h0.map (IsScalarTower.toAlgHom ℤ D.host.K D.host.E)
  have hc : IsIntegral ℤ (D.host.conj (((w : D.host.K)) : D.host.E)) :=
    hI.map ((D.host.conj : D.host.E →ₐ[ℚ] D.host.E).restrictScalars ℤ)
  have hb := bE_isIntegral D
  have hcw : D.host.conj (((w : D.host.K)) : D.host.E) =
      (a : D.host.E) - (b' : D.host.E) * D.host.sqd := by
    rw [hw, map_add, map_mul, map_ratCast, map_ratCast, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.G0.portHelper02d603570b0f]; ring
  constructor
  · apply int_of_isIntegral D
    have e : ((2 * a : ℚ) : D.host.E) = (((w : D.host.K)) : D.host.E) + D.host.conj (((w : D.host.K)) : D.host.E) := by
      rw [hcw, hw]; push_cast; ring
    rw [e]; exact hI.add hc
  · apply int_of_isIntegral D
    have e : ((2 * D.host.d * b' : ℚ) : D.host.E) =
        -(D.host.sqd * (((w : D.host.K)) : D.host.E) +
          (-D.host.sqd) * D.host.conj (((w : D.host.K)) : D.host.E)) := by
      rw [hcw, hw]; push_cast
      linear_combination (2 * (b' : D.host.E)) * CS.s_sq D
    rw [e]; exact ((hb.mul hI).add (hb.neg.mul hc)).neg
