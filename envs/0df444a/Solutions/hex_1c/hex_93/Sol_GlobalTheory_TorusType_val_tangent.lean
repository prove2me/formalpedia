-- Prove2me | solution 1 for GlobalTheory.TorusType.val_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:44.844967+00:00
-- url     : https://prove2.me/submissions/2a2d5055-9fa4-405c-bd3c-4be8d77d9b51

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Theorems.hex_45.hex_77.Thm_GlobalTheory_TorusType_exists_char
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open GlobalTheory GlobalTheory.TorusType
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.TorusType
theorem _root_.solution [IsLocalRing R] {φ : D.X → R} {ν : GtPt D (epsR R)} (ht : GtTanR ν) (hb : ν.b = 1)
    (hφ : ∀ (x : D.X) j, ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D (epsR R) ν.b x) j →
      TrivSqZeroExt.snd (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) =
        TrivSqZeroExt.fst (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) * φ x)
    (χ : D.X) {S' : Type} [CommRing S'] (f : DualNumber R →+* S') (z : Sp S') {J} (hJ : Good D.P.L z J) :
    (val (ν.s χ) (spMap f) z J).val = toStkA z (f (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (φ χ))) := by
  have := ConstTan.isLocalRing_dual R
  obtain ⟨u, hu⟩ := exists_char ν hb χ
  obtain ⟨g₀, hz, hp⟩ := ht
  have h₁ : u.fst = 1 := by
    obtain ⟨I, hI⟩ := ConstFam.exists_good' D.P.isLB (cpt R)
    have e := (val_one _).symm.trans ((val_corr hI (hz.2 χ) (𝟙 _)).symm.trans ((val_corr hI (hp.2 χ) (𝟙 _)).trans
      (val_pull hI _ _ _)))
    rw [Category.id_comp] at e
    exact toStkA_injective ((hu _ _ _ I hI).symm.trans ((congrArg Units.val e.symm).trans (map_one _).symm))
  have h₂ : u.snd = φ χ := by
    obtain ⟨I, hI⟩ := ConstFam.exists_good' D.P.isLB (cpt (DualNumber R))
    have hm := (top_le_iff_cpt (𝟙 (Sp (DualNumber R))) _).2 (hI.mem (DegPre.gtφT D (epsR R) ν.b χ) (𝟙 _))
    have e := hu _ (RingHom.id _) _ I hI
    rw [show spMap (RingHom.id (DualNumber R)) = 𝟙 _ from Spec.map_id _] at e
    have e' := toStkA_injective ((toStkA_valR (𝟙 _) _ _ hm _).trans e)
    exact (congrArg TrivSqZeroExt.snd e').symm.trans ((hφ χ _ hm).trans
      ((congrArg (fun q => TrivSqZeroExt.fst q * φ χ) e').trans (by rw [RingHom.id_apply, h₁, _root_.one_mul])))
  rw [hu _ f z J hJ, ← h₁, ← h₂, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
end GlobalTheory.TorusType
