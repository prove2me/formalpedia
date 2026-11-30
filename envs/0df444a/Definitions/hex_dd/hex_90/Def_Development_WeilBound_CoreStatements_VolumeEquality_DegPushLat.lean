-- Prove2me | Definitions.hex_dd.hex_90.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushLat
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushLat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T23:26:21.43463+00:00
-- url     : https://prove2.me/theorems/dd905013-5082-50a5-88da-a4a2cab299ed
-- title:
--   Deg Push Lat
-- statement:
--   Definitions and structural lemmas for Deg Push Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushLat.lean

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison
import Definitions.hex_27.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsCompatibleGeneric
import Definitions.hex_db.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstantsGenericPointStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω₀ : Type} [Field Ω₀] {ξ₀ : Sp Ω₀ ⟶ Y.X} {Li₀ : Type}
  [AddCommGroup Li₀] [Module Ω₀ Li₀] (M₀ : LieModel Y.t.G ξ₀ Li₀) (ρ₀ : 𝓞 E →+* Module.End Ω₀ Li₀) (cst₀ : c.F →+* Ω₀)
  (b : ∀ s, Fin (labelRk D s) → Li₀)
def coordSet (s : CMType H ⊕ CMType H) (y₀ : Y.X) : Set (Fin (labelRk D s) → Ω₀) :=
  {a | ∃ h : genPt ξ₀ ⤳ y₀, ∑ m, a m • b s m ∈ M₀.eigLat ρ₀ (cst₀.comp (labelEmb c s)) ⟨y₀, h⟩}
variable {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
end
end SheetDecomposition


