-- Prove2me | solution 3 for GlobalTheory.KMStab.mem_hat_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:52.971975+00:00
-- url     : https://prove2.me/submissions/81914d99-e262-48ba-80af-7c761c779ac6

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.KMStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
theorem solution (L : Set (Fin n → E)) (y : Fin n → RA F E) : y ∈ hat F L ↔ y ∈ latHat F E L := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold latHat; first | tauto | simp_all | grind | aesop)
