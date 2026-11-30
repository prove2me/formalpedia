-- Prove2me | solution 1 for GlobalTheory.IotaAdditive.val_tau_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:23.249253+00:00
-- url     : https://prove2.me/submissions/f3307e48-c64a-4e14-b87b-34b5b98e8b5a

import Mathlib
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IotaAdditive
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {W : (Spec (CommRingCat.of R)).Opens}
namespace GlobalTheory.IotaAdditive
theorem _root_.solution (ψW : PsiOn D W) (a b : D.X) {z : (jK R ⁻¹ᵁ W).toScheme} {J} (hJ : Good D.P.L z J) :
    val (ψW.tau a b) (jK R ∣_ W) z J = val (D.tau a b) (jK R ⁻¹ᵁ W).ι z J := by
  have p : ∀ χ, val (ψW.psi χ) (jK R ∣_ W) z J = val (D.psi χ) (jK R ⁻¹ᵁ W).ι z J := fun χ => by
    have := ((val_pull hJ _ _ _).symm.trans (val_corr hJ (ψW.psi_eq χ) (𝟙 _))).trans (val_pull hJ _ _ _)
    rwa [Category.id_comp, Category.id_comp] at this
  have q : val (D.rigW W) (jK R ∣_ W) z J = val D.rigK (jK R ⁻¹ᵁ W).ι z J :=
    (val_pull hJ _ _ _).trans ((congrArg (fun r => val (L := D.P.L) D.rig r z J)
      (morphismRestrict_ι (jK R) W)).trans (val_pull hJ _ _ _).symm)
  exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (p _) ((val_inv _ _).trans (congrArg (·⁻¹) (p _)))))
    ((val_inv _ _).trans (congrArg (·⁻¹) (p _))))) ((val_inv _ _).trans (congrArg (·⁻¹) q)))).trans
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) rfl (val_inv _ _))) (val_inv _ _))) (val_inv _ _))).symm
end GlobalTheory.IotaAdditive
