-- Prove2me | solution 1 for GlobalTheory.VarFlagLL.tri_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:51:12.85892+00:00
-- url     : https://prove2.me/submissions/f7e834e6-3959-462b-8fbb-c14262d3cd37

import Mathlib
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_1b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartFramesEigenFramesLocalRing
import Definitions.hex_29.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePointFramesTriangularComponent
import Definitions.hex_53.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelCarriesSameFlagsSpecialiseValuationRing
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_d3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoExponentDivisorPullbackFlagCover
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VarFlagLL
open GlobalTheory.FlagMod (FlagCover Frames ev)
open GlobalTheory.ShFam (EigFrame FlagCpt stalkPt genericPt constF)
open GlobalTheory.VarFlag GlobalTheory.VarFlagSpec
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
namespace GlobalTheory.VarFlagLL
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {φ : c.F →+* R} {φ' φ'' : c.F →+* R'} {x : Sp R ⟶ Z.X}
    {x' x'' : Sp R' ⟶ Z.X} {f : EigFrame Z φ x} {ψ : R →+* R'} {g : EigFrame Z φ' x'} {g' : EigFrame Z φ'' x''}
    {t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → R'ˣ} (h : f.Tri ψ g t) (hφ : φ'' = φ') (hx : x'' = x')
    (hv : ∀ τ i, g'.v τ i = g.v τ i) : f.Tri ψ g' t := by
  subst hφ hx
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun τ i => by rw [hv]; exact h3 τ i⟩
end GlobalTheory.VarFlagLL
