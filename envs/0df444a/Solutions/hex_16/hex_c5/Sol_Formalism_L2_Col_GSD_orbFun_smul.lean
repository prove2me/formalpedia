-- Prove2me | solution 1 for Formalism.L2.Col.GSD.orbFun_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:44.553308+00:00
-- url     : https://prove2.me/submissions/21aedf76-598a-458a-baae-e348307259f9

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Theorems.hex_48.hex_ec.Thm_Formalism_L2_Col_GSD_rho_eq_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution {d : S.D} {v : S.V} (hv : ∀ g : S.G, g • d = d → S.ρ g v = v) (g : S.G) :
    S.orbFun d v (g • d) = S.ρ g v := by
  have hx : ∃ g' : S.G, g' • d = g • d := ⟨g, rfl⟩
  unfold GSD.orbFun
  rw [dif_pos hx]
  exact GSD.rho_eq_of_fixed hv hx.choose_spec
end GSD
end Formalism.L2.Col
