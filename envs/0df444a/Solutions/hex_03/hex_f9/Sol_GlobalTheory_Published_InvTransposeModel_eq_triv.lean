-- Prove2me | solution 1 for GlobalTheory.Published.InvTransposeModel.eq_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:35.594563+00:00
-- url     : https://prove2.me/submissions/c5be88e2-4bb8-4511-933f-923f4a0a51ea

import Mathlib
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_c3.hex_f9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotPairedId_4a8da4550ff712ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.InvTransposeModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.Published.InvTransposeModel
theorem _root_.solution (π : CuspSub E 0) : π = CuspSub.triv E (Nat.zero_le 1) := by
  refine CuspSub.ext (((CuspSub.triv E (Nat.zero_le 1)).irred π.V (fun φ _ => ?_) π.stable).resolve_left π.ne_bot)
  refine Submodule.mem_span_singleton.2 ⟨φ.1 1, Subtype.ext (funext fun g => ?_)⟩
  change φ.1 1 * 1 = φ.1 g
  rw [mul_one, show g = 1 from Units.ext (Subsingleton.elim _ _)]
end GlobalTheory.Published.InvTransposeModel
