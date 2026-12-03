-- Prove2me | solution 1 for GlobalTheory.SplitOnto.adj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:08:55.795545+00:00
-- url     : https://prove2.me/submissions/8fa64e88-abf7-4dec-b686-90b6997eea07

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitOnto
variable {A : Type} [CommRing A] {n : ℕ}
variable {c : A →+* A} {G H : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.SplitOnto
theorem _root_.solution (h : G * H = 1) : adj c G H 1 = 1 := by
  rw [adj, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.mul_one, mul_eq_one_comm.1 h]
end GlobalTheory.SplitOnto
