-- Prove2me | solution 1 for GlobalTheory.T.quotient_eq_of_lower_entries_eq_of_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:06.7023+00:00
-- url     : https://prove2.me/submissions/699fb23f-ecc4-4c8c-ac0e-7e66e312077c

import Mathlib
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNxMul
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
import Theorems.hex_1a.hex_58.Thm_GlobalTheory_CompanionTheory_GAKMajInj_maj_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (q q' : Ad3.K.GA.NQ K), (q.out : Matrix (Fin 2) (Fin 2) K) 1 0 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 0 → (q.out : Matrix (Fin 2) (Fin 2) K) 1 1 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 1 → (q.out : Matrix (Fin 2) (Fin 2) K).det = (q'.out : Matrix (Fin 2) (Fin 2) K).det → q = q' := by
  first | exact @GlobalTheory.CompanionTheory.GAKMajInj.maj_inj | exact GlobalTheory.CompanionTheory.GAKMajInj.maj_inj | (intros; apply GlobalTheory.CompanionTheory.GAKMajInj.maj_inj <;> assumption)
end _root_.GlobalTheory.T
