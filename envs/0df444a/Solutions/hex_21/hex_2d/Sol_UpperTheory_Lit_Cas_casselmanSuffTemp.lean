-- Prove2me | solution 1 for UpperTheory.Lit.Cas.casselmanSuffTemp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:43:06.649503+00:00
-- url     : https://prove2.me/submissions/ffd743c5-f3bc-456f-9040-80d1f4eff1b0

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnSuff
import Theorems.hex_9c.hex_d3.Thm_UpperTheory_Lit_Cas_coeffLp_of_heckeWeak
import Theorems.hex_d0.hex_99.Thm_UpperTheory_Lit_Cas_heckeWeak_of_maxExpWeak
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel GlobalTheory.CompanionTheory.CoeffBound
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cas
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : CasselmanSuffTemp k := by
  intro N V _ _ π _ hs hi hu he ε hε
  exact @coeffLp_of_heckeWeak (2 + ε) (by linarith) k _ _ _ _ N V _ _ π hs hi (hA k N V π hs hi) hu
    (heckeWeak_of_maxExpWeak k N V π hs hi hA hF he)
