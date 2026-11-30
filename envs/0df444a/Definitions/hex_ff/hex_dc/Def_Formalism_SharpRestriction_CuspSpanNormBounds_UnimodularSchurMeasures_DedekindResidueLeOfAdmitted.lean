-- Prove2me | Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:44:01.387792+00:00
-- url     : https://prove2.me/theorems/ffdcdcbe-8406-4558-92e5-b32dea1e48d7
-- title:
--   Dedekind Residue Le Of Admitted
-- statement:
--   Definitions and structural lemmas for Dedekind Residue Le Of Admitted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
section Cover
variable {N : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin N))) [DiscreteTopology L] [IsZLattice ℝ L]
def qt_basis : Module.Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
end Cover
end Formalism.MainNotions.LeviCoordinates


