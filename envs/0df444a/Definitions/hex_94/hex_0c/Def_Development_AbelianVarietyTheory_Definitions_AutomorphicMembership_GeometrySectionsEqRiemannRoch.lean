-- Prove2me | Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:56:25.586712+00:00
-- url     : https://prove2.me/theorems/940c30e8-ef04-50e0-897c-f6a697da1a60
-- title:
--   Geometry Sections Eq Riemann Roch
-- statement:
--   Definitions and structural lemmas for Geometry Sections Eq Riemann Roch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeometrySectionsEqRiemannRoch.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_ce.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdlCutProj
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonemptyOffCharts
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions
namespace GlobalTheory.TrueGeo
def geoTrue (F : Type) [Field F] [NumberField F] [StarRing F] : DV.Geo F := geoOf (cxSt F) (cutSt _) (resSt _)
variable {F : Type} [Field F] [NumberField F] [StarRing F]
section Cut
variable (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ} (w : Fin n → Y.Fn)
  (c : Fin Y.dim → Fin n → 𝓞 E)
end Cut
example (n : ℕ) (d : Fin n → ℤ) : (geoTrue F).inter (proj F n) (fun i => d i • projHyp F n) = ∏ i, d i :=
  inter_zsmul_projHyp F n d
example (m : ℤ) : ((geoTrue F).nef (proj F 1) (m • projHyp F 1) ↔ 0 ≤ m) ∧
    ((geoTrue F).big (proj F 1) (m • projHyp F 1) ↔ 0 < m) :=
  ⟨nef_zsmul_projHyp_line F m, big_zsmul_projHyp F 1 le_rfl m⟩
example (Y : (geoTrue F).Var) (σ : F →+* ℂ) (n : ℕ) : Nonempty ((geoTrue F).pts Y σ) ∧
    (geoTrue F).mSmooth (proj F n) σ (projHyp F n) (projMet F σ n) :=
  ⟨Var.nonempty_pts, mSmooth_projMet F σ n⟩
end GlobalTheory.TrueGeo


