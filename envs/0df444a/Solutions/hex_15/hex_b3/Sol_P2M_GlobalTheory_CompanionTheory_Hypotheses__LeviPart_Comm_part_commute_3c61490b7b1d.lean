-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_part_commute_3c61490b7b1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:47.05911+00:00
-- url     : https://prove2.me/submissions/b006559d-3df1-4e97-b847-fbd37ea88136

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_c3.hex_ec.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_disj_zero_43073cbec6e1
import Theorems.hex_f4.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_xJ_frameProj_020f1d7b0a0f
import Theorems.hex_a3.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
import Theorems.hex_7d.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
import Theorems.hex_6d.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_span_39a44138c1ba
import Theorems.hex_95.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_block_disjoint_8ed957b6f42d
import Theorems.hex_1c.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ T : Finset (Fin r), Pairwise fun i j : Option {k // k ∈ T} => ∀ x y : GAd σ J, x ∈ part σ J X Y T i → y ∈ part σ J X Y T j → Commute x y := by
  intro F E _ _ _ _ _ σ hCM n J hJ r X Y hW T i j hij x y hx hy
  rcases i with _ | ⟨k, hk⟩ <;> rcases j with _ | ⟨k', hk'⟩
  · exact absurd rfl hij
  · exact (comm_gl hCM hJ hW hy (fix_of_span hx hk')).symm
  · exact comm_gl hCM hJ hW hx (fix_of_span hy hk)
  · have hne : k ≠ k' := fun e => hij (by subst e; rfl)
    refine comm_gl hCM hJ hW hx (fix_of_perp (Subgroup.mem_inf.1 hy).2 _ ?_ ?_)
    · rw [xJ_frameProj hW]
      exact blockDiag_disj_zero (block_disjoint hk' hk hne.symm) _
    · rw [yJ_frameProj hCM hJ hW]
      exact blockDiag_disj_zero (block_disjoint hk' hk hne.symm) _
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
