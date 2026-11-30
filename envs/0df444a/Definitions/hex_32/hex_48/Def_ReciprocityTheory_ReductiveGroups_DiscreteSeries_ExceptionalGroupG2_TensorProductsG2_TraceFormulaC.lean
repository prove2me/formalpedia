-- Prove2me | Definitions.hex_32.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaC
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T17:06:30.813195+00:00
-- url     : https://prove2.me/theorems/3248b64e-0c0d-5aaf-9048-3f22b417ee34
-- title:
--   Trace Formula C
-- statement:
--   Definitions and structural lemmas for Trace Formula C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/TraceFormulaC.lean

import Definitions.hex_c8.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaA
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS.G2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
abbrev tfL2n (ε : Fin n → Bool) : Type := PiLp 2 (fun _ : Fin n => L2 ε)
def tfRdiag (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ) : tfL2n ε →L[ℂ] tfL2n ε :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => L2 ε)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun c => rreg ε g ∘L ContinuousLinearMap.proj c) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => L2 ε)).toContinuousLinearMap
theorem vectorL2_ext {ε : Fin n → Bool} {v w : tfL2n ε} (h : ∀ c, v c = w c) : v = w := by
  apply WithLp.ofLp_injective
  funext c
  exact h c
theorem tfRdiag_smooth {ε : Fin n → Bool} {v : tfL2n ε} (hv : ∀ c, v c ∈ smD ε (rreg ε)) :
    v ∈ smD ε (tfRdiag ε) := by
  rw [mem_smD_iff]
  have hc : ∀ c, S7.SmoothOnGV ε (fun g => rreg ε g (v c)) := fun c => (mem_smD_iff ε (rreg ε) _).1 (hv c)
  intro g₀ hg₀
  choose U F hU hg hF hEq using fun c => hc c g₀ hg₀
  refine ⟨⋂ c, U c, fun g => WithLp.toLp 2 (fun c => F c g), isOpen_iInter_of_finite hU,
    Set.mem_iInter.2 hg, ?_, ?_⟩
  · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => L2 ε)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun c => (hF c).mono (Set.iInter_subset _ c))
  · intro g hgU hgJ
    refine vectorL2_ext fun c => ?_
    exact hEq c g (Set.mem_iInter.1 hgU c) hgJ
def tfJ (ε : Fin n → Bool) : tfL2n ε →L[ℂ] tfL2n ε :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => L2 ε)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun c => tfSgn ε c • ContinuousLinearMap.proj c) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => L2 ε)).toContinuousLinearMap
section Ph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def tfPh (dual : Bool) (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (y : H)
    (ζ : Fin n → H) : tfL2n ε :=
  WithLp.toLp 2 (fun c => toL2 ε (coefMap dual σ (Pi.single c (tfSgn ε c • y)) ζ))
end Ph
end ReciprocityTheory.ChartRestriction.DS.G2


