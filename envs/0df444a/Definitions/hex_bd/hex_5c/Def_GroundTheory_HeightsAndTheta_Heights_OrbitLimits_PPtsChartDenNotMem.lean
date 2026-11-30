-- Prove2me | Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:32.767892+00:00
-- url     : https://prove2.me/theorems/bd5c73f2-f8ef-572f-99d5-403123a72184
-- title:
--   PPts Chart Den Not Mem
-- statement:
--   Definitions and structural lemmas for PPts Chart Den Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
namespace PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
def segreConeMap (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) :
    MvPolynomial ((k : K) → ι k) ℂ →ₐ[ℂ]
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) :=
  aeval fun a => X () * C (Ideal.Quotient.mk J (PtsSegreChart.segrePoly a))
open Classical in

def projForm {e : ℕ} (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (r : Fin (e + 1)) :
    MvPolynomial ((k : K) → ι k) ℂ :=
  ∑ a, C (Ψ (fun b => if a = b then 1 else 0) r) * X a
end PtsChartDenNotMem
end GroundTheory.Heights₂.Heights


