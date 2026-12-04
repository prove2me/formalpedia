-- Prove2me | Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:49:52.464044+00:00
-- url     : https://prove2.me/theorems/df4fc1be-3575-5331-88dc-453984e16f1f
-- title:
--   Hermitian Invariant Cell Action
-- statement:
--   Definitions and structural lemmas for Hermitian Invariant Cell Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianInvariantCellAction.lean

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Theorems.hex_91.hex_3b.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sumQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
namespace Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
def lr (hr : 1 ≤ r) : Fin r := ⟨r - 1, by omega⟩
section Br1
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Br1
section Br2
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
def sumQ {ι : Type} (s : Finset ι) {t : ℕ} (κ : ι → Mx k r → ℂ) (a b : ι → Fin t → Fin (2 * r + k + 1))
    (u : ι → ℂ) (f : Mx k r → X) : Mx k r → X :=
  fun x => ∑ i ∈ s, κ i x • qminorOp (EH k r) (a i) (b i) (u i) f x
end Br2
end
end Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3


