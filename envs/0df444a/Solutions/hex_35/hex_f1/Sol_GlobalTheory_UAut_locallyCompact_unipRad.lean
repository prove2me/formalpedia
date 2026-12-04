-- Prove2me | solution 1 for GlobalTheory.UAut.locallyCompact_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:30:51.605437+00:00
-- url     : https://prove2.me/submissions/71808430-a8dd-4dee-827a-89cb6fa1d8b0

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_1a.hex_27.Thm_GlobalTheory_UAut_locallyCompact_unipFlag
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_UAut_unipFlag_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.AutomorphicL2Unitary (LeftInv MemL2Quotient stdDom isFundamentalDomain_stdDom)
open GlobalTheory.Cusp (Cocompact constTermOn)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {r : ℕ} {H H' K K' N : Subgroup (GAd σ J)} {φ c c' : GAd σ J → ℂ} {C : Matrix (Fin n) (Fin r) E}
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hC : IsIsoCols σ J C)
include h hJ hC
namespace GlobalTheory.UAut
theorem _root_.solution : LocallyCompactSpace (unipRad σ J C) :=
  unipFlag_const (σ := σ) (J := J) C 0 ▸ locallyCompact_unipFlag hJ (sigma_sigma h) hC _
end GlobalTheory.UAut
