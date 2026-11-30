-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.isUnit_det_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:58.655128+00:00
-- url     : https://prove2.me/submissions/4cd4d125-b6d4-4f8a-adce-dfa17da1017c

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O : Type} [CommRing O] [IsLocalRing O]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι O)
    (G : GL ι (IsLocalRing.ResidueField O)) (h : X.map (IsLocalRing.residue O) = G.1) : IsUnit X.det := by
  apply isUnit_of_map_unit (IsLocalRing.residue O)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h]
  exact Matrix.isUnits_det_units G
end GlobalTheory.CompanionTheory.Jp.Hgt
