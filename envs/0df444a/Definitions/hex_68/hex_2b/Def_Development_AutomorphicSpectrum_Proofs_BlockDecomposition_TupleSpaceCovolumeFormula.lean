-- Prove2me | Definitions.hex_68.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleSpaceCovolumeFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleSpaceCovolumeFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:45.503923+00:00
-- url     : https://prove2.me/theorems/682ba537-afb4-5054-8228-4865c299a621
-- title:
--   Tuple Space Covolume Formula
-- statement:
--   Definitions and structural lemmas for Tuple Space Covolume Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TupleSpaceCovolumeFormula.lean

import Mathlib
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.TupCovolume
open MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SiegelND.DxN PositivityTheory.SiegelWeilFormula.KWhit.MeasP
open scoped TensorProduct
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def ratCoord {d M n : ℕ} (b : Module.Basis (Fin d) F E) (Y : Fin n → Fin M → E) : Fin n × (Fin M × Fin d) → F :=
  fun p => b.repr (Y p.1 p.2.1) p.2.2
def ofCoord {d M n : ℕ} (b : Module.Basis (Fin d) F E) (c : Fin n × (Fin M × Fin d) → F) : Fin n → Fin M → E :=
  fun a i => ∑ l, c (a, (i, l)) • b l
end Coord
section Main
open GroundTheory.Global
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing
end Main
end GlobalTheory.CompanionTheory.SiegelND.TupCovolume
end


