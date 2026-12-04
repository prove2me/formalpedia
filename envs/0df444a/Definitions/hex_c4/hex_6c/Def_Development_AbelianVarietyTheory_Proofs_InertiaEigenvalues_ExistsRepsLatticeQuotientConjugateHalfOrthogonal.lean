-- Prove2me | Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepsLatticeQuotientConjugateHalfOrthogonal
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepsLatticeQuotientConjugateHalfOrthogonal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:19:00.049537+00:00
-- url     : https://prove2.me/theorems/c46c2084-9d98-5698-b01c-aa24277ddf33
-- title:
--   Exists Reps Lattice Quotient Conjugate Half Orthogonal
-- statement:
--   Definitions and structural lemmas for Exists Reps Lattice Quotient Conjugate Half Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepsLatticeQuotientConjugateHalfOrthogonal.lean

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.DownLift.GenQuot
open GlobalTheory.PlaceModel
variable {D : D7} {S T : HSp D}
end GlobalTheory.DownLift.GenQuot
end


