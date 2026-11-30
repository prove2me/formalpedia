-- Prove2me | solution 1 for GlobalTheory.CM.LieMetric.vecLine_norm_sq_eq_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:48.967404+00:00
-- url     : https://prove2.me/submissions/d8afdf9a-c46f-4c76-afa8-740cee7a502f

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_e8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_VecLineNormSqEqForm
import Theorems.hex_b3.hex_07.Thm_GlobalTheory_CM_LieMetric_form_eq_pi_mul_hermForm
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_KeyFibre_exists_isPolFibre_of_keyPB
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_LieComb_isLieComb_iff_tanExp
import Theorems.hex_09.hex_28.Thm_GlobalTheory_LieComb_tanExp_single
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieMetric
namespace GlobalTheory.CM.LieMetric
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (K : Type) [Field K] [NumberField K] (A : Out.PolAV (Sp (𝓞 K))) (x : KeyIn K) (φ : x.P.A.left ⟶ A.A.left) (hf : IsPolFibre (algebraMap (𝓞 K) K) A x.P φ) (h : HermFam K (Fin x.P.g → K)), (GenFib.mk x.P φ hf x.v x.basis : GenFib A).IsHerm h → ∀ (i : Fin x.P.g) (ℓ : MLine K), IsVecLine A x φ i ℓ → ∀ s : K →+* ℂ, ℓ.n s ^ 2 = (h.form s (Pi.single i 1) (Pi.single i 1)).re := by
  intro hU hL K _ _ A x φ hf h H i ℓ hℓ s
  obtain ⟨xs, u, Hm, χ, W, hg, hpb, hA, hW, e⟩ := hℓ.2.2 s
  obtain ⟨ψ, hg', hψ, hv⟩ := GlobalTheory.KeyFibre.exists_isPolFibre_of_keyPB K ℂ s x xs hpb
  have hc : IsLieComb (Pi.single i 1) x.v (x.v i) :=
    (LieComb.isLieComb_iff_tanExp _ _).2 (LieComb.tanExp_single x.basis.1 i).symm
  have hv' : IsVecOver s ψ (x.v i) (xs.v (i.cast hg.symm)) := hv (i.cast hg.symm)
  have := form_eq_pi_mul_hermForm hU hL K A (GenFib.mk x.P φ hf x.v x.basis) h H s xs.P ψ u Hm χ hψ hA
    _ _ _ _ _ _ W W hc hc hv' hv' hW hW
  rw [e]
  refine Eq.trans ?_ (congrArg Complex.re this).symm
  rw [Complex.re_ofReal_mul]
  rfl
end GlobalTheory.CM.LieMetric
