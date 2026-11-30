-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvU.diagPow_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:17:48.745855+00:00
-- url     : https://prove2.me/submissions/342373b4-5314-4eba-be6b-96cc54a02630

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace DiscreteGroups.sglob.LConvU
theorem _root_.solution (c : Fin n → ℤ) (x : GL (Fin n) F) (i j : Fin n) :
    ((diagPow F n c * x * (diagPow F n c)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (GLnLocal.uniformizer F : F) ^ c i * x i j * (GLnLocal.uniformizer F : F) ^ (-c j) := by
  rw [Units.val_mul, Units.val_mul, coe_diagPow]
  change (diagonal (fun i => (GLnLocal.uniformizer F : F) ^ c i) * (x : Matrix (Fin n) (Fin n) F) *
    diagonal fun i => (GLnLocal.uniformizer F : F) ^ (-c i)) i j = _
  rw [mul_diagonal, diagonal_mul]
end DiscreteGroups.sglob.LConvU
