-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GAKMajInj.maj_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:06.374826+00:00
-- url     : https://prove2.me/submissions/e5a2d09a-80fb-4062-af16-e5b98eae1113

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNxMul
import Theorems.hex_17.hex_d3.Thm_GlobalTheory_CompanionTheory_GAKMajInj_exists_nx_mul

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GAKMajInj
namespace GlobalTheory.CompanionTheory.GAKMajInj
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (q q' : Ad3.K.GA.NQ K),
    (q.out : Matrix (Fin 2) (Fin 2) K) 1 0 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 0 →
    (q.out : Matrix (Fin 2) (Fin 2) K) 1 1 = (q'.out : Matrix (Fin 2) (Fin 2) K) 1 1 →
    (q.out : Matrix (Fin 2) (Fin 2) K).det = (q'.out : Matrix (Fin 2) (Fin 2) K).det →
    q = q' := by
  intro K _ _ q q' h0 h1 hd
  obtain ⟨x, hx⟩ := exists_nx_mul K q.out q'.out h0 h1 hd
  have hr : (QuotientGroup.rightRel (Ad3.K.GA.nU K)) q.out q'.out :=
    QuotientGroup.rightRel_apply.2 ⟨Multiplicative.ofAdd x, eq_mul_inv_of_mul_eq hx⟩
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact Quotient.sound hr
end GlobalTheory.CompanionTheory.GAKMajInj
