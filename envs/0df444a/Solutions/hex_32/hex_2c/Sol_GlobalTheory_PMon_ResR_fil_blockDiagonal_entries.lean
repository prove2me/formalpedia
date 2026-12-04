-- Prove2me | solution 1 for GlobalTheory.PMon.ResR.fil_blockDiagonal_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:00.119118+00:00
-- url     : https://prove2.me/submissions/4ce762d3-573c-4693-bad7-75ec16be199e

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_bf.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBdRPlusUnitMatrixRestrictionLatticeMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
namespace GlobalTheory.PMon.ResR
theorem _root_.solution {r : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (V : Fin r → Matrix n n P.R.BdR) (h : ∀ m i j, V m i j ∈ Fil P 0) :
    ∀ a b, Matrix.blockDiagonal V a b ∈ Fil P 0 := fun a b => by
  rw [Matrix.blockDiagonal_apply]
  split_ifs
  · exact h _ _ _
  · exact Fil_zero_mem 0
end GlobalTheory.PMon.ResR
