-- Prove2me | solution 2 for GlobalTheory.SysFin.genAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:17.180748+00:00
-- url     : https://prove2.me/submissions/165f2bd8-fc3b-40ad-9825-7581e1858aa9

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
variable {D : D7}
namespace GlobalTheory.SysFin
theorem _root_.solution {l : ℕ} {Q Q' : Finset (PlE D.host)} (hQ : Q ⊆ Q') {v : PlE D.host} {k : ℕ}
    (h : GenAt D l Q' v k) : GenAt D l Q v k :=
  ⟨h.1, h.2.1, h.2.2.1, fun hv => h.2.2.2.1 (hQ hv), h.2.2.2.2⟩
end GlobalTheory.SysFin
