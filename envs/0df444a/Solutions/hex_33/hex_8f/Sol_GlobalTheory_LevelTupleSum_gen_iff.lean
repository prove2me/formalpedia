-- Prove2me | solution 1 for GlobalTheory.LevelTupleSum.gen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:05.549193+00:00
-- url     : https://prove2.me/submissions/5c9288c9-7fd1-4485-b0af-9b95b03ce20a

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_66.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelTupleSumEqRational
import Theorems.hex_4f.hex_83.Thm_GlobalTheory_LevelTupleSum_map_injective
import Theorems.hex_62.hex_2b.Thm_GlobalTheory_LevelTupleSum_map_five
import Theorems.hex_fa.hex_59.Thm_GlobalTheory_LevelTupleSum_map_twentyfive
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_LevelTupleSum_map_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.LevelTupleSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LevelTupleSum
theorem _root_.solution {X : Data E r} {x : Frame X.Ψ r} (hx : x ∈ X.dom) (A : TorusAt X x)
    (t : Fin r → Fin r → E) :
    Gen X.Λ t ↔ (∀ j, ((5 : ℂ) ^ 2) • A.φ (t j) ∈ A.T.L) ∧ ∀ z ∈ A.T.L, ∃ c : Fin r → 𝓞 E, ∃ y ∈ A.T.L,
      z = ∑ j, act (c j) (((5 : ℂ) ^ 2) • A.φ (t j)) + (5 : ℂ) • y := by
  have key : ∀ (c : Fin r → 𝓞 E) (y : Fin r → E),
      A.φ (∑ j, (c j : E) • ((25 : E) • t j) + (5 : E) • y) =
        ∑ j, act (c j) (((5 : ℂ) ^ 2) • A.φ (t j)) + (5 : ℂ) • A.φ y := by
    intro c y
    rw [map_add, map_sum, map_five]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [A.act_eq, map_twentyfive]
  refine and_congr (forall_congr' fun j => by rw [← map_twentyfive, map_mem_iff hx]) ⟨fun h z hz => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (A.lat z).1 hz
    obtain ⟨c, y, hy, rfl⟩ := h u hu
    exact ⟨c, A.φ y, (map_mem_iff hx A y).2 hy, key c y⟩
  · obtain ⟨c, y, hy, e⟩ := h _ ((map_mem_iff hx A u).2 hu)
    obtain ⟨w, hw, rfl⟩ := (A.lat y).1 hy
    exact ⟨c, w, hw, map_injective hx A (by rw [key, e])⟩
end GlobalTheory.LevelTupleSum
