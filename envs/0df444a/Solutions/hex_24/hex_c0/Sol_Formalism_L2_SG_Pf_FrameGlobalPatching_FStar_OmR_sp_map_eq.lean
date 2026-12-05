-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.sp_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:48.440804+00:00
-- url     : https://prove2.me/submissions/2fcdca54-9af0-4b3b-91aa-69d9009e3ac0

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_04.hex_c6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_cs
import Theorems.hex_c5.hex_14.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_last
import Theorems.hex_df.hex_a1.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_X_le_sp
import Theorems.hex_ae.hex_e7.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_e
import Theorems.hex_82.hex_5f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_orth
import Theorems.hex_e0.hex_1f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z_orthX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
theorem solution (hn : n ∈ NLam Λ F) :
    (Submodule.span E (Set.range F.fl.fvec)).map (n : S.V →ₗ[E] S.V) = Submodule.span E (Set.range F.fl.fvec) := by
  apply Submodule.eq_of_le_of_finrank_eq _ (LinearEquiv.finrank_map_eq n _)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have hX := X_le_sp F.fl
  have e : (n : S.V →ₗ[E] S.V) (F.fl.fvec b) = F.fl.fvec b + (n (F.fl.fvec b) - F.fl.fvec b) := by
    simp
  rw [e]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨b, rfl⟩) (hX ?_)
  refine Fin.lastCases ?_ (fun i => ?_) b
  · rw [fvec_last]; exact nl_orth hn (z_orthX F.fl)
  · rw [fvec_cs]; exact nl_e hn i
