-- Prove2me | Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:45:13.357561+00:00
-- url     : https://prove2.me/theorems/503d22e7-e944-53d0-81cd-4f7f9be997f4
-- title:
--   Poly Pb
-- statement:
--   Definitions and structural lemmas for Poly Pb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
namespace GlobalTheory.Amb
variable {k : Type} [CommRing k]
def sumTensEquiv (σ τ : Type) : MvPolynomial (τ ⊕ σ) k ≃+* MvPolynomial σ k ⊗[k] MvPolynomial τ k :=
  (MvPolynomial.sumAlgEquiv k τ σ).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial σ k)).symm.toRingEquiv
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
def prodChart (e : Sp (MvPolynomial σ k) ⟶ X) (e' : Sp (MvPolynomial τ k) ⟶ Y)
    (he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k))
    (he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)) :
    Sp (MvPolynomial (τ ⊕ σ) k) ⟶ pullback f g :=
  spMap (sumTensEquiv σ τ).symm.toRingHom ≫ (pullbackSpecIso k (MvPolynomial σ k) (MvPolynomial τ k)).inv ≫
    pullback.map _ _ f g e e' (𝟙 _) (by rw [Category.comp_id, he]; rfl) (by rw [Category.comp_id, he']; rfl)
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}
end GlobalTheory.Amb


