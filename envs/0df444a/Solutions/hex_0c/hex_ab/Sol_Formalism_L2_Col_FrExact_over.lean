-- Prove2me | solution 1 for Formalism.L2.Col.FrExact.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:59:49.339935+00:00
-- url     : https://prove2.me/submissions/23807d41-76da-44a1-b132-e9ff7148efa7

import Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
import Definitions.hex_7e.hex_f0.Def_Formalism_LocalToGlobal_Columns_TwQExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
namespace Formalism.L2.Col
namespace FrExact
theorem _root_.solution {q : QLoc hc n Q Θ} {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {p : DecoF E n ST SG Q} (h : FrExact q x p) :
    FrOver q x p := by
  refine ⟨h.1, fun P => ?_⟩
  rw [h.2 P, inv_mul_cancel]
  exact (q.U P).one_mem
end FrExact
end Formalism.L2.Col
