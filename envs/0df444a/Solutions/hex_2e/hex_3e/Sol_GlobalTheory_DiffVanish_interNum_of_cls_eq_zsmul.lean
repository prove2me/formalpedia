-- Prove2me | solution 1 for GlobalTheory.DiffVanish.interNum_of_cls_eq_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:31.734714+00:00
-- url     : https://prove2.me/submissions/8931d5c1-a0c2-4f90-a649-4b9c4c1b8ecb

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules} {d : ℕ}
  {ι : Type} [Fintype ι] {L : ι → LB X} {M A B : LB X}
open GlobalTheory.DiffVanish
variable (h : DiffVanish (d + 1) (chiPic k F))
include h
namespace GlobalTheory.DiffVanish
theorem _root_.solution {P Q : Fin d → LB X} (hP : ∀ i, (P i).IsLB) (hQ : ∀ i, (Q i).IsLB)
    (n : Fin d → ℤ) (e : ∀ i, cls (Q i) (hQ i) = n i • cls (P i) (hP i)) :
    interNum k F Q = (∏ i, n i) * interNum k F P := by
  rw [← h.form_cls hQ, ← h.form_cls hP, funext e, MultilinearMap.map_smul_univ, smul_eq_mul]
end GlobalTheory.DiffVanish
