-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.fracModIntTwist_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:50:38.41423+00:00
-- url     : https://prove2.me/submissions/7660de27-0b69-44e7-a422-b77e98904426

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (g : ↥(GK K)) (x : ↥LL.1) :
    fracModIntTwist P K LL g (FracModInt.mk LL x) =
      FracModInt.mk LL (algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) * x) := by
  rw [fracModIntTwist, Formalism.GaloisCohomology.scalRep_apply, ← map_smul]
  congr 1
end GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
