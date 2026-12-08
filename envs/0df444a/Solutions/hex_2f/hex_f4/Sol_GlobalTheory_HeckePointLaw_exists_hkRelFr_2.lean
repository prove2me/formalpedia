-- Prove2me | solution 2 for GlobalTheory.HeckePointLaw.exists_hkRelFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:01:57.223171+00:00
-- url     : https://prove2.me/submissions/58dc0d6b-873c-4ef9-9658-7f0f71dc5c60

import Mathlib
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Theorems.hex_b1.hex_8f.Thm_GlobalTheory_HeckePointLaw_exists_basis_image
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_50.hex_05.Thm_GlobalTheory_HeckeFrCompare_hkRelFr_ofTransport_iff
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_HeckeFrCompare_isog_iff
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_HeckePointLaw_exists_etale_isHkIsog
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
theorem _root_.solution (h : IsSplitOff l P p) {tr : Transport Xo c} (ht : TrTotal Xo c tr P p i) (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω) (C : hkKer (Xo := Xo) P p i Ω y) :
    ∃ z, hkRelFr P p i (ofTransport tr) Ω y C z := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap c.F Ω).injective
  obtain ⟨x', ψ, f, hψ, -, het, -⟩ := exists_etale_isHkIsog Xo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 y.x C.1 C.2
  have hΨ := (isog_iff ((Nat.Prime.coprime_iff_not_dvd h.2.2.1).2 h.2.2.2.2) _ _ _ _).1 ⟨f, hψ⟩
  have : Etale (conj y.x x' ψ) := by rw [conj_apply]; infer_instance
  obtain ⟨s', hs', htr⟩ := ht Ω y.x x' C.1 _ y.s y.x_over C.2 hΨ y.gen
  choose u' h₁ h₂ h₃ using fun τ => exists_basis_image (c := c) hΨ.2.1 (Nat.cast_ne_zero.2 h.2.2.1.ne_zero) τ
    (y.u τ) (y.tan τ) (y.eig τ) (y.basis τ)
  exact ⟨⟨x', hψ.1.trans y.x_over, u', fun τ j => (h₁ τ j).2.1, h₂, h₃, s', hs'⟩,
    (hkRelFr_ofTransport_iff h i tr Ω y C _).2 ⟨_, hΨ, h₁, htr⟩⟩
end GlobalTheory.HeckePointLaw
