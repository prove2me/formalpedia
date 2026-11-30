-- Prove2me | Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:22.515389+00:00
-- url     : https://prove2.me/theorems/df00a252-597f-5691-b10a-3c23362ab120
-- title:
--   XBundle Ops
-- statement:
--   Definitions and structural lemmas for XBundle Ops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XBundleOps.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn.A_bundle_ops
section Gen
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
def loc (R : Subalgebra O Ω) (g : Ω) (hg : g ∈ R) : Subalgebra O Ω where
  carrier := {r | ∃ m : ℕ, g ^ m * r ∈ R}
  mul_mem' := by
    rintro v w ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have e : g ^ (n + m) * (v * w) = g ^ n * v * (g ^ m * w) := by ring
    rw [e]
    exact R.mul_mem hn hm
  add_mem' := by
    rintro v w ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have e : g ^ (n + m) * (v + w) = g ^ m * (g ^ n * v) + g ^ n * (g ^ m * w) := by ring
    rw [e]
    exact R.add_mem (R.mul_mem (R.pow_mem hg _) hn) (R.mul_mem (R.pow_mem hg _) hm)
  algebraMap_mem' r := ⟨0, by simp⟩
end Gen
section Chart
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
  {ι : K → Type} (x : (Σ k, ι k) → Ω)
theorem div_mem (s t : ∀ k, ι k) : mseg x s / mseg x t ∈ chartRing O (mseg x) t :=
  Algebra.subset_adjoin ⟨s, rfl⟩
end Chart
section Ops
variable (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K]
  [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
end Ops
end PositivityTheory.Xgn.A_bundle_ops


