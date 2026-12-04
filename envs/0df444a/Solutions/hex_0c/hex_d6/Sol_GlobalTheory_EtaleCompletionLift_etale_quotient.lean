-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.etale_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:33.599763+00:00
-- url     : https://prove2.me/submissions/e69e036a-aeb0-49b7-aeac-0876cc91f884

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_EtaleCompletionLift_finite_quotient
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_EtaleCompletionLift_formallyUnramified_quotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
variable {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra O S]
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution (hm : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S) [Module.Flat O S]
    [Module.Finite O (S ⧸ maximalIdeal S)] [Algebra.FormallyUnramified O (S ⧸ maximalIdeal S)] (n : ℕ) :
    Algebra.Etale (O ⧸ maximalIdeal O ^ (n + 1)) (S ⧸ (maximalIdeal O ^ (n + 1)).map (algebraMap O S)) := by
  have := finite_quotient hm n
  have := formallyUnramified_quotient hm n
  set I := maximalIdeal O ^ (n + 1)
  have : Module.Finite (O ⧸ I) (S ⧸ I.map (algebraMap O S)) := .of_restrictScalars_finite O _ _
  have : Algebra.FormallyUnramified (O ⧸ I) (S ⧸ I.map (algebraMap O S)) := .of_restrictScalars O _ _
  have : Algebra.FinitePresentation (O ⧸ I) (S ⧸ I.map (algebraMap O S)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.Flat (O ⧸ I) (S ⧸ I.map (algebraMap O S)) :=
    .of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv
  exact .of_formallyUnramified_of_flat
end GlobalTheory.EtaleCompletionLift
