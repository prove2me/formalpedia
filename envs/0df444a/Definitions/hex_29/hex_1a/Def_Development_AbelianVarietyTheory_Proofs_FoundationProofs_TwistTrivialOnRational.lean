-- Prove2me | Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:59.957974+00:00
-- url     : https://prove2.me/theorems/291a1510-29e9-5e0f-9ceb-a5ffe9b95ba2
-- title:
--   Twist Trivial On Rational
-- statement:
--   Definitions and structural lemmas for Twist Trivial On Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistTrivialOnRational.lean

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
namespace GlobalTheory.TraceLattice
section Datum
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.OnTies GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
def DetOne (γ : LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l) : Prop :=
  LinearMap.det (LinearMap.baseChange (𝓞 E ⧸ l.Mb) (liftLa γ)) = 1
end Datum
section Move
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.ShortMove
open scoped TensorProduct
variable {D : D7}
def TwistTrivialOnRational (T : Full D) (j : ℕ) : Prop :=
  ∀ γ₀ ∈ Formalism.L2.Theta.GQ (T.V j T.σ₀),
    T.xi (Matrix.GeneralLinearGroup.det (Formalism.L2.Theta.finHom (T.V j T.σ₀) γ₀)) = 1
def GoodDatum (T : Top D) (j : ℕ) (w : WeightFamilies.Wt D j) (Λ : GenLat D.host.E w.n) (N : ℕ)
    (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F) : Prop :=
  Λ.Unimod ∧ Λ.TrivAt (badN D) ∧ Λ.TrivAt (T.dδ j w.n).l₂.M ∧ Λ.LevOK N (T.dδ j w.n).l₂.M ∧ P ∈ harmL T.Q.c Λ (wtA w)
def IsSeries (T : Top D) (j : ℕ) (w : WeightFamilies.Wt D j) (Λ : GenLat D.host.E w.n) (N : ℕ)
    (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F) (x : Fin w.n → (T.Q.Dw j).La) (f : T.R j) : Prop :=
  AdmX (l := T.Q.l) (decide (w.n = D.R.nV)) x ∧ f ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n ∧
    IsShortRule (T.Q.Xo j) T.Q.c (T.dδ j w.n) Λ N x P f
variable {j : ℕ} {w : WeightFamilies.Wt D j}
abbrev mv (T : Top D) (j : ℕ) (γ : LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l) : T.R j →ₗ[T.Q.c.F] T.R j :=
  actLev (Xo := T.Q.Xo j) T.Q.c (levFull (T.Q.Dw j) T.Q.l) γ
end Move
end GlobalTheory.TraceLattice


