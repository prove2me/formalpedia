-- Prove2me | Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:56:59.03813+00:00
-- url     : https://prove2.me/theorems/1c77b85e-32d1-540e-acb1-95493bf6a3f4
-- title:
--   Weil Action Vacuum Eq Residue Det Char Of Frame Stabilize
-- statement:
--   Definitions and structural lemmas for Weil Action Vacuum Eq Residue Det Char Of Frame Stabilize, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionVacuumEqResidueDetCharOfFrameStabilize.lean

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliserStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmulStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacLaw
variable {D : D7}
def detScal (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (P : Finset (Pl D.host.E)) (c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (k : GA D V) : ℂˣ :=
  ∏ PP ∈ P, c PP (Matrix.GeneralLinearGroup.det (redFn β PP (finE V k)))
end GlobalTheory.VacLaw
end


