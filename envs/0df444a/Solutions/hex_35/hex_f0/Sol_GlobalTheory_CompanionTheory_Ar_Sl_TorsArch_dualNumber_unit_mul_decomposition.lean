-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.dualNumber_unit_mul_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:34:17.76967+00:00
-- url     : https://prove2.me/submissions/3664cfe2-2a81-46f1-95ff-b2d745597649

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution {T A0 r Aw q F ϑ : ℂ} {m n : ℕ} (hr : r ≠ 0) (hq : q ≠ 0) (hF : F ≠ 0) (hA0 : A0 ≠ 0)
    (hE : T * (A0 * r ^ m) ^ n = (ϑ * q ^ n) ^ m * Aw ^ n) (hc : Aw * q ^ m / F = A0 * r ^ m / r) :
    T * r ^ n = ϑ ^ m * F ^ n := by
  have hc0 : A0 * r ^ m / r ≠ 0 := div_ne_zero (mul_ne_zero hA0 (pow_ne_zero _ hr)) hr
  generalize hcdef : A0 * r ^ m / r = c at hc hc0
  have h1 : A0 * r ^ m = c * r := by rw [← hcdef]; field_simp
  have h2 : Aw * q ^ m = c * F := by rw [div_eq_iff hF] at hc; exact hc
  have h3 : (ϑ * q ^ n) ^ m * Aw ^ n = ϑ ^ m * (Aw * q ^ m) ^ n := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]; ring
  rw [h1, h3, h2, mul_pow, mul_pow] at hE
  apply mul_left_cancel₀ (pow_ne_zero n hc0)
  linear_combination hE
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
