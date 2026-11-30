-- Prove2me | solution 1 for GlobalTheory.FamAlg.ker_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:19.917678+00:00
-- url     : https://prove2.me/submissions/579db746-b4e8-41d0-8943-afd43484ec0e

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_00.hex_c8.Thm_GlobalTheory_FamAlg_eval_eq_zero_of_mem_vanIdeal
import Theorems.hex_b8.hex_97.Thm_GlobalTheory_FamAlg_ev_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {σ R Hh : Type} [CommRing R] (d : ℕ) (p : Hh → σ → R) :
    LinearMap.ker (ev d p) = part (vanIdeal d p) d := by
  ext F
  constructor
  · intro hF
    exact Ideal.subset_span ⟨F.2, fun h => (ev_apply d p F h).symm.trans (congrFun (LinearMap.mem_ker.1 hF) h)⟩
  · intro hF
    have hF' : F.1 ∈ vanIdeal d p := hF
    rw [LinearMap.mem_ker]
    ext h
    rw [ev_apply, eval_eq_zero_of_mem_vanIdeal d p hF' h, Pi.zero_apply]
end GlobalTheory.FamAlg
