-- Prove2me | solution 1 for GlobalTheory.SysFin.intCast_mem_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:24:59.746573+00:00
-- url     : https://prove2.me/submissions/ce732981-784d-489c-9e3e-f20dd8b2089f

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenvalueSystemSetFiniteStatement
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationPointEigenSystemMemStatement
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFactsStatement
import Definitions.hex_ce.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.SysFin
open GlobalTheory.CoefDuty
namespace GlobalTheory.SysFin
theorem _root_.solution {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n N : ℤ} (hd : n ∣ N)
    (h : (n : 𝓞 K) ∈ v.asIdeal) : (N : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨b, rfl⟩ := hd
  push_cast
  exact Ideal.mul_mem_right _ _ h
end GlobalTheory.SysFin
