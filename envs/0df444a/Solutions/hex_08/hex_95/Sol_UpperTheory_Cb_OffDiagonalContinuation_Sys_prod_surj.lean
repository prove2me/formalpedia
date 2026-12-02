-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.Sys.prod_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:31.275947+00:00
-- url     : https://prove2.me/submissions/66fc0205-6ed5-40c5-aab3-420621f8ba38

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
namespace UpperTheory.Cb.OffDiagonalContinuation
namespace Sys
theorem _root_.solution [IsFiltered J] {S T : Sys.{u} J} (hS : S.Surj) (hT : T.Surj) : (S.prod T).Surj := by
  rintro ⟨a, b⟩
  obtain ⟨j, y, rfl⟩ := hS a
  obtain ⟨k, z, rfl⟩ := hT b
  exact ⟨IsFiltered.max j k, (S.ρ (IsFiltered.leftToMax j k) y, T.ρ (IsFiltered.rightToMax j k) z),
    Prod.ext (S.ι_ρ _ y) (T.ι_ρ _ z)⟩
end Sys
end UpperTheory.Cb.OffDiagonalContinuation
