-- Prove2me | Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:37:12.834478+00:00
-- url     : https://prove2.me/theorems/14819423-543b-5162-b954-257c5c5b45b7
-- title:
--   Intersection Number Eq Line Height
-- statement:
--   Definitions and structural lemmas for Intersection Number Eq Line Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/IntersectionNumberEqLineHeight.lean

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
namespace CoverDenseAlt.HtF
open CoverDenseAlt.Rename₂
open GroundTheory.Heights₂.Heights (blockIdx flatCone unflatCone Cone BlockNonzero orbitIdeal coordField coordVec height
  blockNonzero_unflatCone_iff chartMonomial)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def stdLine (m : K → ℕ) : HermLine ι where
  a k := ((2 * m k : ℕ) : ℤ)
  h z := ∏ k, (∑ i, ‖z ⟨k, i⟩‖ ^ 2) ^ m k
  pos z hz := Finset.prod_pos fun k _ => pow_pos (by
    obtain ⟨i, hi⟩ := hz k
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩) _
  smul c z _ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [norm_mul, mul_pow, zpow_natCast]
    rw [← Finset.mul_sum, mul_pow, pow_mul]
variable [DecidableEq K] {n : K → ℕ} (e : ∀ k, ι k ≃ blockIdx n k)
def toNum (A : HermLine ι) (hA : IsSmoothHerm A) : GroundTheory.Heights₂.Heights.HermLine n where
  deg := A.a
  metric z := A.h (pull e (flatCone z))
  metric_pos z hz := A.pos _ ((nz_pull e _).2 ((blockNonzero_unflatCone_iff (flatCone z)).1 hz))
  metric_smul c z hc _ := A.smul c (pull e (flatCone z)) hc
  metric_smooth := by
    have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Cone n ℂ => pull e (flatCone z)) :=
      contDiff_pi.2 fun p => contDiff_pi.1 (contDiff_pi.1 contDiff_id p.1) (e p.1 p.2)
    exact ContDiffOn.comp hA hu.contDiffOn fun z hz =>
      (nz_pull e _).2 ((blockNonzero_unflatCone_iff (flatCone z)).1 hz)
end CoverDenseAlt.HtF


