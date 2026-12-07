-- Prove2me | solution 1 for GlobalTheory.SqZeroPt.exists_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:03.369965+00:00
-- url     : https://prove2.me/submissions/d8400aee-e70c-43e4-b66c-c70d872987b6

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDual
import Theorems.hex_63.hex_23.Thm_GlobalTheory_SqZeroPt_kappa_eq_epsIso
import Theorems.hex_fd.hex_81.Thm_GlobalTheory_LieVB_TangentSurj_tangent_surjective
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_LieVB_dualApp_tangent
import Theorems.hex_f7.hex_85.Thm_GlobalTheory_OmegaGlobal_dualApp_top_bijective
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
open GlobalTheory.LieVB GlobalTheory.Conormal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt
namespace GlobalTheory.SqZeroPt
theorem _root_.solution (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] :
    (GlobalTheory.LieVB.omega A).IsQuasicoherent →
      (∀ (l : Wmod A →ₗ[O] O), ∃ (v : TM O O ⟶ A) (h : zeroSec O O ≫ v = η[A]),
        ∀ w, Phi v h w = l w) := by
  intro hqc l
  let f : Γ(GlobalTheory.LieVB.omega A, ⊤) →ₗ[Γ(Sp O, ⊤)] Γ(Sp O, ⊤) :=
    { toFun := fun w => cst O (l w)
      map_add' := fun w w' => (congrArg (cst O) (l.map_add w w')).trans (map_add _ _ _)
      map_smul' := fun r w => by
        obtain ⟨a, rfl⟩ : ∃ a, r = cst O a := ⟨toO O r, (Iso.hom_inv_id_apply _ _).symm⟩
        have e : l (cst O a • w) = a * l w := l.map_smul a w
        exact (congrArg (cst O) e).trans (map_mul _ _ _) }
  obtain ⟨lam, hlam⟩ := (GlobalTheory.OmegaGlobal.dualApp_top_bijective (GlobalTheory.LieVB.omega A)).2 f
  obtain ⟨x, hx⟩ := GlobalTheory.LieVB.TangentSurj.tangent_surjective O A lam
  refine ⟨x.1, epsZero_comp x, fun w => ?_⟩
  have h1 := dualApp_tangent x (V := ⊤) w
  rw [hx] at h1
  have h2 : GlobalTheory.VB.dualApp lam (le_refl ⊤) w = cst O (l w) := LinearMap.congr_fun hlam w
  refine (kappa_eq_epsIso O _).trans ?_
  exact (congrArg (toO O) (h1.symm.trans h2)).trans (Iso.inv_hom_id_apply _ _)
end GlobalTheory.SqZeroPt
