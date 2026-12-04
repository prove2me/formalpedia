-- Prove2me | Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:56:06.928508+00:00
-- url     : https://prove2.me/theorems/54d34f8a-44e8-56c1-81f7-86004f599006
-- title:
--   Modulus Unramified Char Det Hecke Double Coset Split
-- statement:
--   Definitions and structural lemmas for Modulus Unramified Char Det Hecke Double Coset Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModulusUnramifiedCharDetHeckeDoubleCosetSplit.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitDetValue
open GlobalTheory.SplitHecke
section Local
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
section Chart
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
end Chart
end GlobalTheory.SplitDetValue


