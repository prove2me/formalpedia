-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLine.isGrNorm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:56.129721+00:00
-- url     : https://prove2.me/submissions/cc3933fd-6e79-499c-97d1-9f1213808ec0

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlagStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_centre_cj
import Theorems.hex_f2.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_lieVal_conj
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_leadMinor_conj
import Theorems.hex_31.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_leadMinor_conj
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_91.hex_99.Thm_GlobalTheory_T_hodge_inner_product_conjugate
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLine
open scoped ComplexConjugate
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {z : Spec (CommRingCat.of ℂ) ⟶ X}
variable {Li : Type} [AddCommGroup Li] [Module Ω Li]
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.HodgeLine
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (T : SAB H X)
    (M : LieModel T.G ξ Li) (V : Lat ξ Li) {r : ℕ} {b₀ : Fin r → Li} {i : Fin r} {t : Ω} {ν : ℝ}
    (h : M.IsGrNorm T.PP.L V b₀ i z t ν) : M.IsGrNorm T.PP.L V b₀ i (cj z) t ν := by
  obtain ⟨h1, b, Γ, hs, hf, hb, ⟨v, hv, hΓ⟩, hpd, rfl⟩ := h
  have hc := centre_cj z
  have h1' : genPt ξ ⤳ centre (cj z) := hc ▸ h1
  refine ⟨h1', b, Γ.map (starRingEnd ℂ), hs, ?_, hb, ⟨fun i => cjTan (v i), fun i => lieVal_conj M (hv i),
    fun p q => GlobalTheory.T.hodge_inner_product_conjugate E H X T z (v p) (v q) _ _ _ rfl rfl (hΓ p q)⟩,
    (show Γ.transpose = Γ.map (starRingEnd ℂ) from Matrix.ext fun i j => (hpd.1.apply j i).symm) ▸ hpd.transpose, ?_⟩
  · have : (⟨centre (cj z), h1'⟩ : Cpt ξ) = ⟨centre z, h1⟩ := Subtype.ext hc
    rw [this]
    exact hf
  · rw [leadMinor_conj, leadMinor_conj]
end GlobalTheory.CompanionTheory.Ar.HodgeLine
