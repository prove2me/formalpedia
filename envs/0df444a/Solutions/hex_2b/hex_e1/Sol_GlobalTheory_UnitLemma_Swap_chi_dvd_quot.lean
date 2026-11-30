-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.chi_dvd_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:00.515531+00:00
-- url     : https://prove2.me/submissions/5bc9c41d-a8f6-4d96-9d69-c574973533aa

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_UnitLemma_Swap_chi_dvd
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (B : InvAlg K) (I : Ideal B.A)
    (hs : (LinearMap.mulLeft K.E (Ideal.Quotient.mk I B.g)).charpoly.Separable) (f : K.O[X])
    (hf : aeval B.g f ∈ I) :
    (LinearMap.mulLeft K.E (Ideal.Quotient.mk I B.g)).charpoly ∣ f.map (algebraMap K.O K.E) := by
  refine chi_dvd (Ideal.Quotient.mk I B.g) hs (f.map (algebraMap K.O K.E)) ?_
  rw [Polynomial.aeval_map_algebraMap]
  have : Ideal.Quotient.mk I B.g = Ideal.Quotient.mkₐ K.O I B.g := rfl
  rw [this, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact hf
end GlobalTheory.UnitLemma.Swap
