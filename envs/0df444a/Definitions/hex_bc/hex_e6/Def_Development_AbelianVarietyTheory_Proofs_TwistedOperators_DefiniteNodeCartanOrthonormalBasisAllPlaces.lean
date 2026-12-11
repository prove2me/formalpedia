-- Prove2me | Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteNodeCartanOrthonormalBasisAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteNodeCartanOrthonormalBasisAllPlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T21:49:24.594882+00:00
-- url     : https://prove2.me/theorems/bce6cf42-381e-5903-87f4-3fd9b48985ad
-- title:
--   Definite Node Cartan Orthonormal Basis All Places
-- statement:
--   Definitions and structural lemmas for Definite Node Cartan Orthonormal Basis All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefiniteNodeCartanOrthonormalBasisAllPlaces.lean

import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowReal
section DefOnb
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end DefOnb
end GlobalTheory.RowReal


