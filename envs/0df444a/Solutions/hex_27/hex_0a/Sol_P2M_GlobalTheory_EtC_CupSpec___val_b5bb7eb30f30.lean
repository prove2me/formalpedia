-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:56.86883+00:00
-- url     : https://prove2.me/submissions/7d0a7bae-14ab-4c99-8cc6-4503fa3d990a

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 1)) :
    (((SimplexCategory.δ i).toOrderHom v : Fin (n + 2)) : ℕ) = if (v : ℕ) < i then (v : ℕ) else v + 1 := by
  change ((i.succAbove v : Fin (n + 2)) : ℕ) = _
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
end GlobalTheory.EtC.CupSpec
