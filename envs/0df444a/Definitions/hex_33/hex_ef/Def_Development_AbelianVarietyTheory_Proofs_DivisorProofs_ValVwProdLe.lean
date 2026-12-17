-- Prove2me | Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:08:43.86157+00:00
-- url     : https://prove2.me/theorems/33ef78d3-3659-54c0-beb0-a308876cb758
-- title:
--   Val Vw Prod Le
-- statement:
--   Definitions and structural lemmas for Val Vw Prod Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValVwProdLe.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHTFrameCpAndNonempty
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.CovTop
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.CovHt.HTDiag
def LatBound : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : Host E), letI := H.starRing;
    ∀ (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]]
    (T : CDVR) (io : c.F →+* T.Fr) (y₀ : IntFr Xo c T io), y₀.IsAlg → ∀ (k : T.Fr →+* ℂ_[p]) (kO : T.V →+* 𝓞_ℂ_[p])
    (P : Point p (Valued.v : Valuation ℂ_[p] ℝ≥0) 𝓞_ℂ_[p] (𝓞 E)) (ψ : P.A.A.left ⟶ Xo.univ.t.G.left),
    (letI := io.toAlgebra; PointOver P y₀.1.x k kO ψ) →
    ∀ (τ : E →+* ℂ) (w : P.V), w ∈ htLat c P τ →
      w ∈ Submodule.span ℂ_[p] (P.wRec (embInt c P.integers τ) : Set P.V) →
      ∀ a : ℂ_[p], ‖a‖ ≤ (p : ℝ) ^ (-htEx E p) → a • w ∈ P.wRec (embInt c P.integers τ)
def DiagBound : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]] (T : CDVR) (io : c.F →+* T.Fr)
    (y₀ : IntFr Xo c T io), y₀.IsAlg → ∀ (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] ℂ_[p]) (y z : FrPt Xo c ℂ_[p]),
    IsHTFrameCp p y₀ k y → (letI := io.toAlgebra; FrMap k y₀.1 z) →
    ∃ t : Ix Dw → ℂ_[p]ˣ, FrBor t z y ∧ ‖(t none : ℂ_[p])‖ = 1 ∧
      ∀ s, 1 ≤ ‖(t (some s) : ℂ_[p])‖ ∧ ‖(t (some s) : ℂ_[p])‖ ≤ (p : ℝ) ^ htEx E p
end GlobalTheory.CovHt.HTDiag
namespace GlobalTheory.CovHt.HTDiag
end GlobalTheory.CovHt.HTDiag


