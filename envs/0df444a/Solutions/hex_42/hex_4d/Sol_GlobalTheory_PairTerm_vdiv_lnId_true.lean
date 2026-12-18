-- Prove2me | solution 1 for GlobalTheory.PairTerm.vdiv_lnId_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:37:47.17368+00:00
-- url     : https://prove2.me/submissions/5dd69176-90c3-44e9-8387-7877adce3200

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Theorems.hex_e1.hex_ad.Thm_GlobalTheory_PairTerm_vdiv_lnId_false
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_ShFam_Pad_NModel_vdiv_dual
import Theorems.hex_8a.hex_9c.Thm_GlobalTheory_ShFam_Pad_vdiv_dual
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory GlobalTheory.PairTerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (z : admitted Y i₀)
namespace GlobalTheory.PairTerm
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (d : ℕ) (st) {x : Letter Dw}
    (h : letterOf Dw st.1 = some x) :
    vdiv hp hW d _ _ (lnId z hp hW (true, st)) = -vdiv hp hW d _ _ (z.genId hp hW h) := by
  rw [← vdiv_lnId_false z hp hW d st h]
  exact vdiv_dual hp hW d _ _ _
end GlobalTheory.PairTerm
