-- Prove2me | Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T20:54:05.391413+00:00
-- url     : https://prove2.me/theorems/e41d937d-0d94-5765-a676-4a328dd046a3
-- title:
--   Split Loc
-- statement:
--   Definitions and structural lemmas for Split Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLoc.lean

import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
namespace GlobalTheory.HeckeSplitAll
def splitLoc (D : D7) : Set (AE D)ˣ :=
  {x | ∃ e, IsSplitIdem D e ∧ (e + cA D e) * ((x : AE D) - 1) = (x : AE D) - 1}
def modSet (D : D7) (N : ℕ) : Set (AE D)ˣ :=
  {x | infPart D (x : AE D) = 1 ∧
    (∃ r ∈ intAE D, finPart D (x : AE D) - 1 = (N : Af D.host.F ⊗[D.host.F] D.host.E) * r) ∧
    finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D}
def grpH (D : D7) (N : ℕ) : Subgroup (AE D)ˣ :=
  Subgroup.closure (Set.range (Units.map (incA D).toMonoidHom) ∪ splitLoc D ∪ modSet D N)
end GlobalTheory.HeckeSplitAll


