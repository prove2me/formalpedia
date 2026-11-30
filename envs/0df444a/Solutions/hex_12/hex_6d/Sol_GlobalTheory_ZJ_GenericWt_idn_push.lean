-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.idn_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:54:01.336402+00:00
-- url     : https://prove2.me/submissions/28bf04e6-6cd4-4b3b-951a-74deaf3dfb9f

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_a1.hex_30.Thm_GlobalTheory_ZJ_GenericWt_push_surjective
import Theorems.hex_07.hex_a1.Thm_GlobalTheory_ZJ_GenericWt_le_push
import Theorems.hex_65.hex_18.Thm_GlobalTheory_ZJ_GenericWt_ev_push
import Theorems.hex_e7.hex_6e.Thm_GlobalTheory_ZJ_GenericWt_inK_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G']
  {F : G'.left ⟶ G.left} [IsAffineHom F] (hF : IsGrpPullback G' G f F) {C : Charts G.left}
  {a a' : {i // C.wt i = C.c₀}} {T : Over S'}
include hF
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution (u : Γ(G.left, C.W a)) (v : Γ(G.left, C.W a')) :
    Idn (C.pull F) a a' ((F.app _).hom u) ((F.app _).hom v) T ↔ Idn C a a' u v (Over.mk (T.hom ≫ f)) := by
  have e := (map_one (pushHom hF T)).symm
  constructor
  · intro h k g hk h₁ h₂ h₃ h₄
    obtain ⟨k, rfl⟩ := push_surjective hF k
    obtain ⟨g, rfl⟩ := push_surjective hF g
    have m := (map_mul (pushHom hF T) k g).symm
    rw [← ev_push hF m ((le_push hF m _).2 h₄), ← ev_push hF e ((le_push hF e _).2 h₂),
      ← ev_push hF (k := k) rfl h₁, ← ev_push hF (k := g) rfl h₃]
    exact h k g ((inK_push hF k).2 hk) _ _ _ _
  · intro h k g hk h₁ h₂ h₃ h₄
    have m := (map_mul (pushHom hF T) k g).symm
    have := h _ (pushHom hF T g) ((inK_push hF k).1 hk) h₁ ((le_push hF e _).1 h₂) h₃ ((le_push hF m _).1 h₄)
    rw [← ev_push hF m h₄, ← ev_push hF e h₂] at this
    exact this.trans (congrArg₂ (· * ·) (ev_push hF rfl h₁ h₁ u).symm (ev_push hF rfl h₃ h₃ v).symm)
end GlobalTheory.ZJ.GenericWt
