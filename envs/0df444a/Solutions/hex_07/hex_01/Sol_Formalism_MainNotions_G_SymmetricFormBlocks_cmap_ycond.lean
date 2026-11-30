-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.cmap_ycond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:13.130859+00:00
-- url     : https://prove2.me/submissions/4a52ea07-6ae5-4b53-8848-f19086e0f563

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_f0.hex_83.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_glAct
import Theorems.hex_2f.hex_01.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sk_ycond_stable
import Theorems.hex_95.hex_5d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sk_ycond_supp
import Theorems.hex_a7.hex_b8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_mem_restrictSupport
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] (f : KK O →+ ℚ_[p])
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (ι : ℚ_[p] →+* KK O) (_hf : ∀ (a : ℚ_[p]) (x : KK O), f (ι a * x) = a * f x)
    {N r : ℕ} [NeZero r] (LL : ChainLetters N) (j : ℕ) (Mt : WithTop ℤ)
    (y : MvPolynomial (Fin N × Fin r) (KK O)) (hy : y ∈ Formalism.MainNotions.G.YCond (KK O) (r := r) LL j Mt) :
    cmap f y ∈ Formalism.GM.M.YCond p (r := r) (gmL LL) j Mt := by
  set S' : Submodule ℚ_[p] (MvPolynomial (Fin N × Fin r) ℚ_[p]) :=
    Submodule.span ℚ_[p] (cmap f '' (Formalism.MainNotions.G.YCond (KK O) (r := r) LL j Mt : Set _)) with hS'
  have h1 : S' ≤ restrictSupport ℚ_[p] {m | ((Formalism.GM.M.wt (gmL LL) j 0 m : ℤ) : WithTop ℤ) ≤ Mt} := by
    rw [hS', Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact cmap_mem_restrictSupport f z (sk_ycond_supp LL j Mt hz)
  have h2 : Formalism.GM.M.GlStable p (gmL LL) j S' := by
    intro c d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← cmap_glAct]
      exact Submodule.subset_span ⟨_, sk_ycond_stable LL j Mt c d z hz, rfl⟩
    | zero => rw [map_zero]; exact S'.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S'.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact S'.smul_mem a hx
  have h3 : S' ≤ Formalism.GM.M.YCond p (r := r) (gmL LL) j Mt := by
    unfold Formalism.GM.M.YCond
    exact le_sSup ⟨h1, h2⟩
  exact h3 (Submodule.subset_span ⟨y, hy, rfl⟩)
end Formalism.MainNotions.G.SymmetricFormBlocks
