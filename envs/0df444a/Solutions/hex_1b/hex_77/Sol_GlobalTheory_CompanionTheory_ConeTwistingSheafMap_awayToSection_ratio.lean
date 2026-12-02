-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTwistingSheafMap.awayToSection_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:16:18.014471+00:00
-- url     : https://prove2.me/submissions/c2a6c417-89cb-4c83-b344-5add353a1e29

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.ConeTwistingSheafMap
theorem _root_.solution (j k : Fin (N + 1)) :
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)).hom (ratio R N j k) =
      GlobalTheory.ProjSpace.ratio R N j k := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have e := ProjectiveSpectrum.Proj.awayToSection_apply (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X j) (ratio R N j k) x
  refine e.trans ?_
  change _ = Localization.mk (MvPolynomial.X k) ⟨MvPolynomial.X j, x.2⟩
  rw [ratio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    Localization.mk_eq_mk']
  congr 1
  exact Subtype.ext (pow_one _)
end GlobalTheory.CompanionTheory.ConeTwistingSheafMap
