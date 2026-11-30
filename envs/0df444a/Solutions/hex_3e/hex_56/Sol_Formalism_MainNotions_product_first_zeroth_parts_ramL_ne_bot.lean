-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.ramL_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:33:29.295502+00:00
-- url     : https://prove2.me/submissions/5150c522-4e13-4830-a1c3-925577e3fcc8

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_82.hex_6f.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_int_smul_mem
import Theorems.hex_bd.hex_08.Thm_Formalism_MainNotions_product_first_zeroth_parts_finrank_ramSub
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_63.hex_85.Thm_Formalism_HN_DualPolygon_exists_int_smul_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_b9.hex_4a.Thm_UpperTheory_Reformulated_B_DivisibilityWeightConstant_exists_int_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (h : 0 < (D.mem u).A.du) : (D.fm u).ramL ≠ ⊥ := by
  have h1 : (D.fm u).ramSub ≠ ⊥ := by
    intro h0
    have := finrank_ramSub (u := u)
    rw [h0, finrank_bot] at this
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  obtain ⟨r, hr, hrx⟩ := exists_int_smul_mem 0 x
  intro hbot
  have hmem : r • x ∈ (D.fm u).ramL := by
    refine ⟨hrx, ?_⟩
    show r • x ∈ (D.fm u).ramSub
    rw [← algebraMap_smul D.what₂.LL r x]
    exact Submodule.smul_mem _ _ hx
  rw [hbot, Submodule.mem_bot, ← algebraMap_smul D.what₂.LL r x] at hmem
  rcases smul_eq_zero.mp hmem with h0 | h0
  · exact hr ((FaithfulSMul.algebraMap_injective (𝓞 D.what₂.LL) D.what₂.LL) (h0.trans (map_zero _).symm))
  · exact hx0 h0
end Formalism.MainNotions.product_first_zeroth_parts
