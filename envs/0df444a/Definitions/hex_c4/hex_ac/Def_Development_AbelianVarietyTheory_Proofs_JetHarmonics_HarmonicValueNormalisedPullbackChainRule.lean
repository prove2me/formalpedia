-- Prove2me | Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:30:05.220216+00:00
-- url     : https://prove2.me/theorems/c4aca4d3-7cca-5ad6-aa5e-24e550b4c239
-- title:
--   Harmonic Value Normalised Pullback Chain Rule
-- statement:
--   Definitions and structural lemmas for Harmonic Value Normalised Pullback Chain Rule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicValueNormalisedPullbackChainRule.lean

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_0d.hex_fa.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_one
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.ChainRule
section Formal
open GlobalTheory.FrameGeo GlobalTheory.FramePull ReciprocityTheory.ChartRestriction.G.TB
variable {S : Type} [CommRing S] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable [Algebra ℚ S] {B : FB S d O} {h : PS S 2 d}
end Formal
section Jets
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {S : Type} [CommRing S] {d : ℕ}
def sb (m : ℕ) {n : ℕ} (a : Fin n → Pt S 1 d) : Jet S (Fin n × Fin d) m →ₐ[S] Jet S (Fin 1 × Fin d) m :=
  jetSubstPS (m := m) fun p : Fin n × Fin d => a p.1 p.2
variable {m n : ℕ} {a : Fin n → Pt S 1 d} (ha : ∀ i j, MvPowerSeries.constantCoeff (a i j) = 0)
include ha
end Jets
section Global
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
end Global
section Sec
variable {X : Scheme.{0}} {A : Over X} [GrpObj A] {L : LB A.left} {T T' : Over X} {Z : Scheme.{0}}
end Sec
section Chart
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S} (C : ChartAt Xo c y) (m : ℕ)
abbrev sg {n : ℕ} (v : Fin n → 𝓞 E) : jO y C.d m 1 ⟶ jO y C.d m n :=
  homAt y.x (sb m fun i => C.B.A.act (v i))
abbrev px (a : 𝓞 E) : jO y C.d m 1 ⟶ Xo.univ.t.G := C.x m ≫ Xo.univ.t.act.act a
def jv (z : (jO y C.d m 1).left) : PS S 1 C.d →* ((jO y C.d m 1).left).presheaf.stalk z where
  toFun f := gs (𝟙 _) z ⊤ (toΓ _ (Formalism.L2.Pj.psJet m f))
  map_one' := by rw [FBIdJet.psJet_one, map_one, gs_eq _ z ⊤ trivial, map_one, map_one]
  map_mul' f g := by rw [FBIdJet.psJet_mul, map_mul, gs_mul _ z ⊤ trivial]
variable {m} {z : (jO y C.d m 1).left}
variable {J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι}
def ea (z : (jO y C.d m 1).left) (J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι)
    (a b : 𝓞 E) :=
  val (L := Xo.univ.t.PP.L) (φ := cφ ![jpt y C.d C.x m (0 : Fin 2), jpt y C.d C.x m (1 : Fin 2)]) (ε := cε 2) (C.e m)
    (sg C m ![a, b]).left z J
variable (hJ : Good Xo.univ.t.PP.L z J)
include hJ
end Chart
section Weight
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} (c : Coeff l)
end Weight
end GlobalTheory.ChainRule


