-- Prove2me | Definitions.hex_9e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisationDefiniteRealPointFockVectorAction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisationDefiniteRealPointFockVectorAction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:11:10.545033+00:00
-- url     : https://prove2.me/theorems/9e0e59cb-805f-5304-a4f4-5498f8ec4ff4
-- title:
--   Realisation Definite Real Point Fock Vector Action
-- statement:
--   Definitions and structural lemmas for Realisation Definite Real Point Fock Vector Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisationDefiniteRealPointFockVectorAction.lean

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasInfExpMulOfIsOpenKer
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RealFockActionP
section Vac
open Matrix GlobalTheory.VacuumCharacter GlobalTheory.RealFockAction
open scoped ComplexOrder
variable {D : D7} {S T : HSp D}
end Vac
end GlobalTheory.RealFockActionP
end


