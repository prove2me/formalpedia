-- Prove2me | solution 1 for GlobalTheory.EnvLevel.mem_smul_top_of_mem_map_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:12:10.617965+00:00
-- url     : https://prove2.me/submissions/592a8df3-820d-450e-974e-e306a3fe6f02

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisOfCongrBasisModNilpotentIdealStatement
import Definitions.hex_bd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasisStatement
import Definitions.hex_ad.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DigitMonomialsBasisEnvelopeModPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.EnvLevel
namespace GlobalTheory.EnvLevel
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) (p : MvPolynomial ℕ R)
    (hp : p ∈ Ideal.map (MvPolynomial.C : R →+* MvPolynomial ℕ R) I) :
    p ∈ I • (⊤ : Submodule R (MvPolynomial ℕ R)) := by
  rw [MvPolynomial.mem_map_C_iff] at hp
  rw [MvPolynomial.as_sum p]
  refine Submodule.sum_mem _ fun s _ => ?_
  have : MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem_smul (hp s) Submodule.mem_top
end GlobalTheory.EnvLevel
