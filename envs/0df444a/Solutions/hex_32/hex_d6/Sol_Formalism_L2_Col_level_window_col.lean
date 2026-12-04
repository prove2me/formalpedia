-- Prove2me | solution 1 for Formalism.L2.Col.level_window_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:35:55.321646+00:00
-- url     : https://prove2.me/submissions/79034bad-b2de-41c6-abc4-398ad70be3a6

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_b8.hex_39.Thm_Formalism_L2_Col_level_col
import Theorems.hex_bb.hex_d1.Thm_Formalism_L2_Col_DstarC_pos
import Theorems.hex_11.hex_c3.Thm_Formalism_L2_Col_XuC_pos
import Theorems.hex_88.hex_10.Thm_Formalism_L2_Col_XuC_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hfk : X.f ≤ R.k) (u : Pr.Word)
    {dsig : X.Tau → ℝ} (hd : ∀ τ, 0 < dsig τ) {Γ : ℝ} (hΓ : 1 ≤ Γ) (hT : InWindow W Ch dsig Γ u) (lo hi : ℝ)
    (hlo : lo ≤ Real.log (XuC W Ch dsig u)) (hhi : Real.log (XuC W Ch dsig u) ≤ hi) :
    DstarC Pr R dsig * (Γ⁻¹) ^ 2 / 2 ≤ (finrank X.K (MfV W Ch u) : ℝ) ∧
      (finrank X.K (MfV W Ch u) : ℝ) ≤ Real.exp 1 * (DstarC Pr R dsig * (Γ⁻¹) ^ 2) ∧
      Real.log (Pr.T u) ≤ hi + Real.log 2 ∧ lo - 2 * Real.log Γ / ((X.f : ℝ) * R.k) ≤ Real.log (Pr.T u) :=
  level_col W Ch hX hPr hbig hfk u _ Γ _ lo hi (XuC_pos W Ch hX hd u) hΓ (DstarC_pos hX hd) (XuC_pow W Ch hX hd u) hT.1 hT.2
    hlo hhi
end Formalism.L2.Col
