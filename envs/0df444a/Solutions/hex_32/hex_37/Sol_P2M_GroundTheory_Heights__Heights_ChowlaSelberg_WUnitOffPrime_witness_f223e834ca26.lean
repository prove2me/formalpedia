-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_witness_f223e834ca26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:38.845988+00:00
-- url     : https://prove2.me/submissions/d0e52251-24aa-49f1-894c-6fabf8262e70

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
import Theorems.hex_7e.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeEnd_cmLatticeCyclo3_a5392b02bba6
import Theorems.hex_be.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_primeCyclo3_8fc2390b02ce
import Theorems.hex_a4.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_primeCyclo3_mem_30c5787874a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Module IntermediateField
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace WUnitOffPrime
theorem _root_.solution :
    ∃ (σ : cyclo3 →+* ℂ) (L : PeriodPair) (𝔭 : (Ideal (𝓞 cyclo3))⁰),
      latticeEnd L = cmRing σ ∧ (𝔭 : Ideal (𝓞 cyclo3)).IsPrime ∧
        (Ideal.absNorm (𝔭 : Ideal (𝓞 cyclo3))).Prime :=
  ⟨cyclo3Embedding, cmLatticeCyclo3, ⟨primeCyclo3, primeCyclo3_mem⟩, latticeEnd_cmLatticeCyclo3,
    Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_primeCyclo3]; exact Nat.prime_three),
    by rw [absNorm_primeCyclo3]; exact Nat.prime_three⟩
end WUnitOffPrime
end GroundTheory.Heights₂.Heights.ChowlaSelberg
