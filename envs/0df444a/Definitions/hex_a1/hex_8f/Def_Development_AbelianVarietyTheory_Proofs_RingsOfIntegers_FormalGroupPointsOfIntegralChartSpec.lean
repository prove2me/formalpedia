-- Prove2me | Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T04:59:53.798061+00:00
-- url     : https://prove2.me/theorems/a18fa38b-07f1-5e7f-88ee-08ac8d8e668e
-- title:
--   Formal Group Points Of Integral Chart Spec
-- statement:
--   Definitions and structural lemmas for Formal Group Points Of Integral Chart Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceFormPt
section Grp
variable {S S' Z : Scheme.{0}} {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
variable {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
end Grp
section Jets
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
def Coord (z : GlobalTheory.PowGerm.JetPts G κ) (a : Sp V ⟶ G.left) (α : κ → V) : Prop :=
  ∀ m : ℕ, ∃ ψ : Jet V κ m →ₐ[V] V ⧸ maximalIdeal V ^ (m + 1),
    (∀ p, ψ (Ideal.Quotient.mk _ (MvPolynomial.X p)) = Ideal.Quotient.mk _ (α p)) ∧
    spMap (Ideal.Quotient.mk (maximalIdeal V ^ (m + 1))) ≫ a =
      spMap (ψ : Jet V κ m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ (z m).left
def evJ (α : κ → V) (hα : ∀ i, α i ∈ maximalIdeal V) (m : ℕ) : Jet V κ m →ₐ[V] V ⧸ maximalIdeal V ^ (m + 1) :=
  Chart.jetLift V ((maximalIdeal V).map (Ideal.Quotient.mk _)) (by rw [← Ideal.map_pow, Ideal.map_quotient_self])
    (fun i => Ideal.Quotient.mk _ (α i)) fun i => Ideal.mem_map_of_mem _ (hα i)
variable [IsAdicComplete (maximalIdeal V) V]
omit [IsAdicComplete (maximalIdeal V) V]
end Jets
section Ops
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {d : ℕ}
end Ops
end GlobalTheory.PlaceFormPt


