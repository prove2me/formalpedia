-- Prove2me | solution 1 for Formalism.L2.Col.tud_unit_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:37:53.493594+00:00
-- url     : https://prove2.me/submissions/7a18e526-d274-4ab4-9090-8bb7d5054da1

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) {n : ℕ} [NeZero n]
  {cls : Type} (s : cls → DecoSet X.E n (Pr.vT u) Pr.vGs) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) : Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P * cO X.E (Pr.piT u)) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P.1.asIdeal), ← map_sub, mul_comm]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (tieInv_spec hPr u P)
end Formalism.L2.Col
