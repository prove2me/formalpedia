-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NerveNorm.eN_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:47.303642+00:00
-- url     : https://prove2.me/submissions/9325bdc0-03b9-4c73-bd13-6384c698cf45

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_CompanionTheory_NerveNorm_cosMap_apply
import Theorems.hex_63.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866
import Theorems.hex_fb.hex_d8.Thm_GlobalTheory_CompanionTheory_NerveNorm_exists_stutter
import Theorems.hex_3f.hex_17.Thm_GlobalTheory_CompanionTheory_NerveNorm_zero_of_degenerate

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {P : Type} [PartialOrder P]
namespace GlobalTheory.CompanionTheory.NerveNorm
theorem _root_.solution [Finite P] (F : Pᵒᵖ ⥤ CommAlgCat.{0} R) (n : ℕ) (hn : Nat.card P < n + 1) :
    eN F (n + 1) = 0 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  show eN F (n + 1) f c = 0
  obtain ⟨i, hi⟩ := exists_stutter n hn c
  have h0 := congrFun (LinearMap.congr_fun (cosMap_σ_eN F n i) f)
    ((SimplexCategory.δ i.castSucc).toOrderHom.monotone.functor ⋙ c)
  rw [LinearMap.comp_apply, cosMap_apply, LinearMap.zero_apply, Pi.zero_apply] at h0
  have hlast : (SimplexCategory.δ i.castSucc).toOrderHom (Fin.last n) = Fin.last (n + 1) := by
    show i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1)
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))]
    exact Fin.succ_last n
  have hfun : (SimplexCategory.σ i).toOrderHom.monotone.functor ⋙
      ((SimplexCategory.δ i.castSucc).toOrderHom.monotone.functor ⋙ c) = c := by
    fapply CategoryTheory.Functor.ext
    · intro k
      show c.obj (i.castSucc.succAbove (i.predAbove k)) = c.obj k
      by_cases hk : k = i.castSucc
      · subst hk
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
        exact hi.symm
      · rw [Fin.succAbove_predAbove hk]
    · intro _ _ _
      exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact zero_of_degenerate F (eN F (n + 1) f) hfun _ (congrArg c.obj hlast.symm) h0
end GlobalTheory.CompanionTheory.NerveNorm
