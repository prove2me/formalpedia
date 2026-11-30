-- Prove2me | solution 1 for GlobalTheory.T.square_integrable_of_hecke_spectral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:45.099185+00:00
-- url     : https://prove2.me/submissions/f073514d-8367-49c2-a404-8062a60c6d9f

import Mathlib
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_d7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectralStatement
import Theorems.hex_25.hex_a3.Thm_GlobalTheory_CompanionTheory_SqIntHecke_isSqIntCoeff_of_heckeSpectral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible → IsAdmissible π → Zls.UnitaryCentral π → Zls.HeckeSpectral π → IsSqIntCoeff π := by
  first | exact @GlobalTheory.CompanionTheory.SqIntHecke.isSqIntCoeff_of_heckeSpectral | exact GlobalTheory.CompanionTheory.SqIntHecke.isSqIntCoeff_of_heckeSpectral | (intros; apply GlobalTheory.CompanionTheory.SqIntHecke.isSqIntCoeff_of_heckeSpectral <;> assumption)
end _root_.GlobalTheory.T
