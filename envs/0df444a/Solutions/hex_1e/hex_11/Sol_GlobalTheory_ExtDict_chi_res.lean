-- Prove2me | solution 1 for GlobalTheory.ExtDict.chi_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:21.30086+00:00
-- url     : https://prove2.me/submissions/bffcf952-8493-43eb-8a36-612693bf926b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
namespace GlobalTheory.ExtDict
theorem _root_.solution (g : ↥(GK K)) (k : ℕ) :
    algebraMap ↥(OL LL) ↥LL.1 ((W.χΓ (W.resΓ g) : ↥(OL LL)) ^ k) =
      algebraMap ℚ_[l] ↥LL.1 ((P.χQ g : ℚ_[l]) ^ k) := by
  rw [map_pow, map_pow, W.χΓ_res, P.PD_χ]
end GlobalTheory.ExtDict
