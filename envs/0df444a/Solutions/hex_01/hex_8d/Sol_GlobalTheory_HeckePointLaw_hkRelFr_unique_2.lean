-- Prove2me | solution 2 for GlobalTheory.HeckePointLaw.hkRelFr_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:13:31.585976+00:00
-- url     : https://prove2.me/submissions/50c1805a-53c6-4a48-bb57-3260ed002d8e

import Mathlib
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_HeckeFrCompare_isog_iff
import Theorems.hex_ec.hex_64.Thm_GlobalTheory_HeckePointLaw_isHkIsog_etale_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
open GlobalTheory GlobalTheory.HeckePointLaw
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
namespace GlobalTheory.HeckePointLaw
theorem _root_.solution (h : IsSplitOff l P p) {tr : Transport Xo c} (ht : TrUnique Xo c tr P p i) (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω) (C : hkKer (Xo := Xo) P p i Ω y) (z z' : FrPt Xo c Ω)
    (hz : hkRelFr P p i (ofTransport tr) Ω y C z) (hz' : hkRelFr P p i (ofTransport tr) Ω y C z') : z = z' := by
  obtain ⟨ψ, f, hψ, hu, hs⟩ := hz
  obtain ⟨ψ', f', hψ', hu', hs'⟩ := hz'
  obtain ⟨-, k₁, k₂⟩ := isHkIsog_etale_unique Xo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 C.2 hψ
  obtain ⟨x, xo, u, ta, ei, ba, s, ge⟩ := z
  obtain ⟨x', xo', u', ta', ei', ba', s', ge'⟩ := z'
  obtain rfl : x' = x := k₁ _ _ _ hψ'
  obtain rfl : ψ' = ψ := k₂ _ _ hψ'
  obtain rfl : u = u' := funext fun τ => funext fun j => by
    obtain ⟨w₁, a₁, b₁, e₁⟩ := hu τ j
    obtain ⟨w₂, a₂, b₂, e₂⟩ := hu' τ j
    obtain rfl : w₁ = w₂ := pullback.hom_ext (a₁.trans a₂.symm) (b₁.trans b₂.symm)
    exact e₁.trans e₂.symm
  obtain rfl : s = s' := ht Ω y.x x' C.1 _ y.s s s' y.x_over C.2
    ((isog_iff ((Nat.Prime.coprime_iff_not_dvd h.2.2.1).2 h.2.2.2.2) _ _ _ _).1 ⟨f, hψ⟩) y.gen ge ge' hs hs'
  rfl
end GlobalTheory.HeckePointLaw
