-- Prove2me | solution 1 for GlobalTheory.KMStab.mem_hat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:03:49.266594+00:00
-- url     : https://prove2.me/submissions/64c34c05-7cb6-4380-8f44-e3833b00c933

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
import Theorems.hex_93.hex_6c.Thm_GlobalTheory_KMStab_hat_eq_latHat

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
namespace GlobalTheory.KMStab
theorem _root_.solution (L : Set (Fin n → E)) (y : Fin n → RA F E) : y ∈ hat F L ↔ y ∈ latHat F E L := by
  have h := hat_eq_latHat (F := F) L
  constructor
  · intro hy; have : y ∈ ((hat F L : AddSubgroup _) : Set _) := hy; rw [h] at this; exact this
  · intro hy; have : y ∈ ((latHat F E L : AddSubgroup _) : Set _) := hy; rw [← h] at this; exact this
end GlobalTheory.KMStab
