-- Prove2me | Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:36:56.827484+00:00
-- url     : https://prove2.me/theorems/5cafa9d2-7ad7-595b-973c-e5a4b8c5da89
-- title:
--   From Model Of Loc Max
-- statement:
--   Definitions and structural lemmas for From Model Of Loc Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMax.lean

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
namespace GlobalTheory.LineNorm.Glue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def IsChart (N : TrueGeo.Model Y) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (φ : PtFn Y) (D : ℕ) (W : N.X.Opens)
    (r : Y.Fnˣ) : Prop :=
  (∀ y, N.j y ∈ W → (D • Δ).IsEqn y r) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ N.X),
      spMap e.O.subtype ≫ yt = y.1 ≫ N.j → ⊤ ≤ yt ⁻¹ᵁ W →
      (D : ℝ) * φ v e y = Real.log (e.w (valAt y.1 (((t (below y.1))⁻¹ ^ D * r : Y.Fnˣ) : Y.Fn)))
variable {Δ : Y.Dv} {t : Y.X → Y.Fnˣ} {φ : PtFn Y}
end GlobalTheory.LineNorm.Glue


