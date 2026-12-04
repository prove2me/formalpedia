-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SmallGram.mem_Vgen_of_mem_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:35.641206+00:00
-- url     : https://prove2.me/submissions/e485370e-f31d-491e-a7a0-e89fe8947ef9

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_84.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeThirdStatement
import Definitions.hex_61.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeFourthStatement
import Definitions.hex_49.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockMatrixGramNormalStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_23.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SmallGram
namespace GlobalTheory.CompanionTheory.Ar.SmallGram
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
    {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    (𝔐 : HodgeCpt Y S y) (s : CMType H ⊕ CMType H) (p : Cpt 𝔐.ξ) {e : 𝔐.Li} (he : e ∈ 𝔐.V s p) : e ∈ 𝔐.Vgen s := by
  obtain ⟨U, hU, b, hb, hf⟩ := (𝔐.vb s : (𝔐.V s).IsVB (labelRk D s) (𝔐.Vgen s)) p (Set.mem_univ p)
  have h2 : 𝔐.V s p = Submodule.span (regAt 𝔐.ξ p) (Set.range b) := (hf p (Set.mem_univ p) hU).2
  have hb' : Submodule.span Ω (Set.range b) = 𝔐.Vgen s := hb
  rw [h2] at he
  rw [← hb']
  have hle : Submodule.span (regAt 𝔐.ξ p) (Set.range b) ≤
      (Submodule.span Ω (Set.range b)).restrictScalars (regAt 𝔐.ξ p) :=
    Submodule.span_le.2 Submodule.subset_span
  exact hle he
end GlobalTheory.CompanionTheory.Ar.SmallGram
