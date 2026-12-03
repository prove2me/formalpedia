-- Prove2me | Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:13.814711+00:00
-- url     : https://prove2.me/theorems/a03ba25f-1b85-4d1b-b072-0f729d5ef04f
-- title:
--   Exists Formal Group Jets Chart
-- statement:
--   Definitions and structural lemmas for Exists Formal Group Jets Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupJetsChart.lean

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
section Alg
variable {V V' : Type} [CommRing V] [CommRing V']
def asJet {κ κ' : Type} {m m' : ℕ} (g : JetR V κ m →ₐ[V] JetR V κ' m') : Jet V κ m →ₐ[V] Jet V κ' m' := g
end Alg
section Geo
variable {V V' : Type} [CommRing V] [CommRing V']
def toAlg {G : Over (Sp V)} {A : Type} [CommRing A] [Algebra V A] (y : overAt (𝟙 (Sp V)) A ⟶ G) : algOver V A ⟶ G :=
  Over.homMk y.left ((Over.w y).trans (Category.comp_id _))
def ofAlg {G : Over (Sp V)} {A : Type} [CommRing A] [Algebra V A] (y : algOver V A ⟶ G) : overAt (𝟙 (Sp V)) A ⟶ G :=
  Over.homMk y.left ((Over.w y).trans (Category.comp_id _).symm)
variable (φ : V →+* V') (G : Over (Sp V)) [GrpObj G] (G' : Over (Sp V')) [GrpObj G'] (Fm : G'.left ⟶ G.left)
  (hP : IsGrpPullback G' G (spMap φ) Fm)
variable {d : ℕ} (z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)) (z' : GlobalTheory.PowGerm.JetPts G' (Fin 1 × Fin d))
  (hz : ∀ m, (z' m).left ≫ Fm = spMap (jetCoef φ (Fin 1 × Fin d) m) ≫ (z m).left)
end Geo
end GlobalTheory.ChartBaseChange


