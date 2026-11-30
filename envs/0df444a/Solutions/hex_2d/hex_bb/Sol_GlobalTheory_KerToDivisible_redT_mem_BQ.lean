-- Prove2me | solution 1 for GlobalTheory.KerToDivisible.redT_mem_BQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:52.176933+00:00
-- url     : https://prove2.me/submissions/5cd7c3ee-714c-4652-bf14-f9b28319b7bb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_ce.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatum
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_d3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisMore
import Definitions.hex_ca.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedFiniteCohomologyQuotients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.KerToDivisible
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
  [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
  {ρ : Representation LL G V}
namespace GlobalTheory.KerToDivisible
theorem _root_.solution (L : Lattice (O := O) ρ) (I : Submodule O ↥L.T) (hI : StableSub L I)
    (a : ↥(latticeCocycles L)) (ha : (Submodule.Quotient.mk a : LatticeCohomology L) = 0) : redT L I a ∈ BQ L I hI := by
  rw [Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨x, hx, hxa⟩ := ha
  refine ⟨I.mkQ ⟨x, hx⟩, ?_⟩
  funext g
  have h1 : evT L g a = actT L g ⟨x, hx⟩ - ⟨x, hx⟩ := Subtype.ext (congrFun hxa g).symm
  show actQ L I hI g (I.mkQ ⟨x, hx⟩) - I.mkQ ⟨x, hx⟩ = I.mkQ (evT L g a)
  rw [h1, map_sub]
  rfl
end GlobalTheory.KerToDivisible
