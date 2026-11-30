-- Prove2me | Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:36:18.439049+00:00
-- url     : https://prove2.me/theorems/7dddaafb-5b2f-5103-947b-ab85928b3fe6
-- title:
--   Is Add Haar Measure Pi
-- statement:
--   Definitions and structural lemmas for Is Add Haar Measure Pi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAddHaarMeasurePi.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 MeasureTheory
open scoped BigOperators
noncomputable section
namespace GlobalTheory.UnitaryTheta
theorem isAddHaarMeasure_pi {ι G : Type} [Fintype ι] [NormedAddCommGroup G] [MeasureSpace G] [BorelSpace G]
    [SecondCountableTopology G] [SigmaFinite (volume : Measure G)] [(volume : Measure G).IsAddHaarMeasure] :
    (volume : Measure (ι → G)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance isAddHaarMeasure_VC (D : D7) (N N' : ℕ) : (volume : Measure (VC D N N')).IsAddHaarMeasure := by
  haveI : (volume : Measure (Fin N → ℂ)).IsAddHaarMeasure := isAddHaarMeasure_pi
  haveI : (volume : Measure (Fin N' → Fin N → ℂ)).IsAddHaarMeasure := isAddHaarMeasure_pi
  exact isAddHaarMeasure_pi
end GlobalTheory.UnitaryTheta


