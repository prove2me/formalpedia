-- Prove2me | Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefinitePeriodDependsOnProductFunction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefinitePeriodDependsOnProductFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:06.200995+00:00
-- url     : https://prove2.me/theorems/92a0dcd2-cf80-50ea-aae9-3f49632deb19
-- title:
--   Definite Period Depends On Product Function
-- statement:
--   Definitions and structural lemmas for Definite Period Depends On Product Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefinitePeriodDependsOnProductFunction.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ComplexOrder
namespace GlobalTheory.RowTens
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
def Nice (M : Vol G) (X : Node) : Prop :=
  (∀ τ, (gramAt D (G.V X) τ).PosDef) ∧ (M.ν X).IsHaarMeasure ∧ IsFundamentalDomain (GQ (G.V X)) (M.fd X) (M.ν X)
variable (W : G.Weil) (t : T)
def bker (j : ℕ) (C : WO (G.V (.top j)) (G.V (.top (j + 1))) → WO (G.V (.top (j + 1))) (G.V (.top (j + 1 + 1))) → ℂ)
    (h₀ : GA D (G.V (.top j))) (h₁ : GA D (G.V (.top (j + 1)))) (h₂ : GA D (G.V (.top (j + 1 + 1)))) : ℂ :=
  W.om (.top t (j + 1)) (h₁, h₂) (fun v => W.om (.top t j) (h₀, h₁) (fun u => C u v) 0) 0
section Ker
variable {j : ℕ} (hj : j + 2 ≤ D.R.m)
  {C : WO (G.V (.top j)) (G.V (.top (j + 1))) → WO (G.V (.top (j + 1))) (G.V (.top (j + 1 + 1))) → ℂ} (hC : IsBiTheta W.ψ _ _ _ C)
include hj hC
variable {M : Vol G} (h0 : Nice M (.top j)) {φ : Fn G (.top j)} (hφ : GlobalTheory.Unf.IsContAut _ φ)
include h0 hφ
variable (h1 : Nice M (.top (j + 1)))
include h1
end Ker
def setPair (u : ColPt G) (j : ℕ) (a : WO (G.V (.top j)) (G.V (.top (j + 1))))
    (b : WO (G.V (.top (j + 1))) (G.V (.top (j + 1 + 1)))) : ColPt G :=
  Function.update (Function.update u j a) (j + 1) b
def cv (C : BiFam G) (u : ColPt G) (k : ℕ) : ℂ := C k (u k) (u (k + 1))
variable {M : Vol G} (hN : ∀ X, DefNode D.R.m X → X ≠ .top D.R.m → Nice M X) {F : Fn G (.grid 0 D.R.m)}
  (hF : GlobalTheory.Unf.IsContAut _ F)
include hN hF
end GlobalTheory.RowTens
end


