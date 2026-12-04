-- Prove2me | Definitions.hex_c0.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohLp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohLp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:18:20.84322+00:00
-- url     : https://prove2.me/theorems/c07b728f-1462-54a8-9d43-ebfa732e99fa
-- title:
--   FStar Coh Lp
-- statement:
--   Definitions and structural lemmas for FStar Coh Lp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohLp.lean

import Mathlib
import Definitions.hex_03.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarIdentPf
import Definitions.hex_0c.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfE
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_97.hex_de.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_iso
import Theorems.hex_b0.hex_83.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_mem_X
import Theorems.hex_df.hex_a0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_mem_X
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4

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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.ScalarFramePf
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Zd : LocDat D)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
section Generic
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
end Generic
section Concrete
variable {D : D7} (Zd : LocDat D) (p : PlF D)
theorem local_beta_mem_x (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (f₁ f₂ : Fin (D.R.rS + 1) → (VS D).V)
    (hg1 : ∀ b, g (f₁ b) = f₂ b) :
    ∀ x ∈ (locH Zd p).X (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)),
      betaP p g x ∈ (locH Zd p).X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) := by
  intro x hx
  refine betaP_mem_X (Z := Zd) (p := p) g f₁ f₂ (sF' Zd p) (isUnit_sF' Zd p) ?_ hx
  intro a
  rw [hg1]
  exact Submodule.subset_span ⟨a, rfl⟩
theorem local_beta_symm_mem_x (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (f₁ f₂ : Fin (D.R.rS + 1) → (VS D).V)
    (hg1 : ∀ b, g (f₁ b) = f₂ b) :
    ∀ x ∈ (locH Zd p).X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)),
      (betaP p g).symm x ∈ (locH Zd p).X (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) := by
  intro x hx
  refine betaP_symm_mem_X (Z := Zd) (p := p) g f₁ f₂ (sF' Zd p) (isUnit_sF' Zd p) ?_ hx
  intro a
  rw [← hg1, LinearEquiv.symm_apply_apply]
  exact Submodule.subset_span ⟨a, rfl⟩
def starPhi (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hiso : ∀ x y, (VS D).hT (g x) (g y) = (VS D).hT x y)
    (f₁ f₂ : Fin (D.R.rS + 1) → (VS D).V) (hg1 : ∀ b, g (f₁ b) = f₂ b) :
    (locH Zd p).Wb (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) ≃ₗ[(D.s.atP p).Ep]
      (locH Zd p).Wb (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) :=
  qEquiv (locH Zd p) (betaP p g) (betaP_iso Zd p g hiso) _ _ (local_beta_mem_x Zd p g f₁ f₂ hg1) (local_beta_symm_mem_x Zd p g f₁ f₂ hg1)
end Concrete
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar


