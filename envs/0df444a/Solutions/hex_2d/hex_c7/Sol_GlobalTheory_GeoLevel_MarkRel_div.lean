-- Prove2me | solution 1 for GlobalTheory.GeoLevel.MarkRel.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:19:05.018814+00:00
-- url     : https://prove2.me/submissions/af67b3a5-38ba-4f48-9641-d4b565ed0c3c

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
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
open GlobalTheory GlobalTheory.GeoLevel
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.GeoLevel
namespace MarkRel
theorem _root_.solution {A A' : Datum H} {Λ Λ' : Submodule (𝓞 E) (Fin r → E)}
    {φ : A.La ≃ₗ[𝓞 E] Λ} {φ' : A'.La ≃ₗ[𝓞 E] Λ'} {t : Dw.La →ₗ[𝓞 E] A.La} {t' : Dw.La →ₗ[𝓞 E] A'.La}
    {γ : Dw.La →ₗ[𝓞 E] Dw.La} {δ δ' : GL (Fin r) E} (h : MarkRel l φ φ' t t' γ δ) (h' : MarkRel l φ φ' t t' γ δ') :
    MarkRel l φ' φ' t' t' LinearMap.id (δ' * δ⁻¹) := by
  obtain ⟨g, hg, hm⟩ := h
  obtain ⟨g', hg', hm'⟩ := h'
  refine ⟨g.symm.trans g', fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨b, rfl⟩ := g.surjective a
    rw [LinearEquiv.trans_apply, g.symm_apply_apply, hg', hg, Matrix.mulVec_mulVec, Units.val_mul, Matrix.mul_assoc,
      Units.inv_mul, Matrix.mul_one]
  · obtain ⟨v, hv⟩ := hm a ha
    obtain ⟨v', hv'⟩ := hm' a ha
    refine ⟨v' - g' (g.symm v), ?_⟩
    have : t' a = g (t (γ a)) - l.M • v := by rw [hv, add_sub_cancel_right]
    rw [LinearMap.id_apply, LinearEquiv.trans_apply]
    conv_lhs => rw [this]
    rw [map_sub, map_sub, g.symm_apply_apply, hv', map_nsmul, map_nsmul, smul_sub, add_sub_assoc]
end MarkRel
end GlobalTheory.GeoLevel
