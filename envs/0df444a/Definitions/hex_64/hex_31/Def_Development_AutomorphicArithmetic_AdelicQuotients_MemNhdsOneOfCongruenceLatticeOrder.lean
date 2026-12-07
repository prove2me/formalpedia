-- Prove2me | Definitions.hex_64.hex_31.Def_Development_AutomorphicArithmetic_AdelicQuotients_MemNhdsOneOfCongruenceLatticeOrder
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_MemNhdsOneOfCongruenceLatticeOrder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:27.995661+00:00
-- url     : https://prove2.me/theorems/6431905a-d6df-5f1c-8d3d-0a0ad20b10af
-- title:
--   Mem Nhds One Of Congruence Lattice Order
-- statement:
--   Definitions and structural lemmas for Mem Nhds One Of Congruence Lattice Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MemNhdsOneOfCongruenceLatticeOrder.lean

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
noncomputable section
namespace UpperTheory.TP.BA.LamTop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} {v : Pl F}
def Ps (b c : Matrix (Fin n) (Fin n) (AE F E)) (f : Fin n × Fin n → AE F E) : Matrix (Fin n) (Fin n) (AE F E) :=
  1 + b * Matrix.of (fun i j => f (i, j)) * c
def Pp (b c : Matrix (Fin n) (Fin n) (AE F E)) (f : Bool × Fin n × Fin n → AE F E) :
    Matrix (Fin n) (Fin n) (AE F E) × Matrix (Fin n) (Fin n) (AE F E) :=
  (Ps b c fun x => f (true, x), Ps b c fun x => f (false, x))
end UpperTheory.TP.BA.LamTop
end


