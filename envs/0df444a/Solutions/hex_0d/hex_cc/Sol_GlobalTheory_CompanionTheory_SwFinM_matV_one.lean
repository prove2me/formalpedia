-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwFinM.matV_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:53.214056+00:00
-- url     : https://prove2.me/submissions/4b32588b-a66e-42e1-8c3a-430a3ed913f5

import Definitions.hex_e2.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_MemLatVIff
import Definitions.hex_98.hex_d3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_FinMatchGen
import Theorems.hex_a3.hex_c5.Thm_GlobalTheory_CompanionTheory_SwFinM_matV_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwFinM
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    PositivityTheory.SiegelWeilFormula.Gen.matV v (1 : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)) = 1 := by
  rw [matV_eq, map_one]
end GlobalTheory.CompanionTheory.SwFinM
