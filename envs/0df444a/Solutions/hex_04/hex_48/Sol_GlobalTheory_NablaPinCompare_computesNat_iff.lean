-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.computesNat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:12:01.118178+00:00
-- url     : https://prove2.me/submissions/53d7da94-7271-401a-b54e-a8c59630e6e6

import Mathlib
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Theorems.hex_4c.hex_a0.Thm_GlobalTheory_NablaPinCompare_isGermIn_unique
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_61.hex_48.Thm_GlobalTheory_GermSectionCompare_isGermIn_iff
import Theorems.hex_8f.hex_ff.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicChartValues_monVal_natCast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.NablaPinCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues GlobalTheory.GermSectionCompare
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S}
variable {d : ℕ} {j : JetPts Xo.univ.t.G y.x d} {e : FrameFam Xo.univ.t.G y.x Xo.univ.t.PP.L j} {B : FBar H S d}
  {cf : Lt1 Dw → Fin d → S} {h : Germ.PS S 2 d} {eL : FrameL Xo.univ.t.G y.x Xo.univ.t.PP.L j}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution {C : BarChart y} (hC : SameData j e B cf h eL C)
    (v : ∀ k : ℤ, SecAt y k → (Lt1 Dw →₀ ℕ) → S) : ComputesNat C v ↔
    ∀ (k : ℕ) (F : SecAt y k), ∃ f, IsGermIn eL k F f ∧ ∀ α, v k F α = IndefiniteRowSideFullHecke.HarmonicChartValues.chartVal c B cf h k f α := by
  letI := H.starRing
  letI := ratAlg c S
  obtain ⟨wP, hc, hf, hp, hg, hr, rfl, hL⟩ := hC
  obtain ⟨w, rfl⟩ := (primEquiv Xo.univ.t).surjective wP
  have g := fun k F f => (isGermIn_iff B.A.act e w eL (fun m => (hL m).2) k F f).trans
    (isGerm_iff y d _ _ _ _ k F f).symm
  have n : ∀ (k : ℕ) f α, IndefiniteRowSideFullHecke.HarmonicChartValues.chartVal c B cf h k f α =
      B.nabVal S h H.w0 k f cf (MvPolynomial.monomial α 1) := fun k f α => monVal_natCast B h H.w0 k f cf α
  constructor
  · rintro ⟨h1, h2⟩ k F
    obtain ⟨f, hf⟩ := h1 k F
    exact ⟨f, (g k F f).2 hf, fun α => (h2 k F f hf α).trans (n k f α).symm⟩
  · refine fun hv => ⟨fun k F => (hv k F).imp fun f hf => (g k F f).1 hf.1, fun k F f hf α => ?_⟩
    obtain ⟨f', h1, h2⟩ := hv k F
    obtain rfl := isGermIn_unique eL k F f f' ((g k F f).2 hf) h1
    exact (h2 α).trans (n k f α)
end GlobalTheory.NablaPinCompare
