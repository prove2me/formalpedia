-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.span_ev_le_range_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:06.19208+00:00
-- url     : https://prove2.me/submissions/7abeca03-05bb-40da-a1d3-d1f207ea3743

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi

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
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution : Submodule.span ℂ (Set.range E.ev) ≤ LinearMap.range E.lin := by
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (E.ev_eq_lin x).symm⟩
end Formalism.L2.Col.GSD.Ev
