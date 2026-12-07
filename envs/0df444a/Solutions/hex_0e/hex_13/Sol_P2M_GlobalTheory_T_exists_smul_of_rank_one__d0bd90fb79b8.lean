-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_smul_of_rank_one__d0bd90fb79b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:30:12.285557+00:00
-- url     : https://prove2.me/submissions/40f9b774-29c0-45ff-9de8-5a33b45e3c86

import Mathlib
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOne
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOneStatement
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_FlatCM_exists_smul_of_rank_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), D.p + D.q = 1 → ∀ γ : D.La →+ D.La, (∀ (s : 𝓞 E) (x : D.La), γ (s • x) = s • γ x) → ∃ g : 𝓞 E, ∀ x, γ x = g • x := by
  first | exact @GlobalTheory.FlatCM.exists_smul_of_rank_one | exact GlobalTheory.FlatCM.exists_smul_of_rank_one | (intros; apply GlobalTheory.FlatCM.exists_smul_of_rank_one <;> assumption)
end _root_.GlobalTheory.T
