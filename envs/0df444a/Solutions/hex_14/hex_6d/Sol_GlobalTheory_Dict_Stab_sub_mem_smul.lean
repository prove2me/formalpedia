-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.sub_mem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:33.288981+00:00
-- url     : https://prove2.me/submissions/1f6e7a10-5cb6-4686-a013-8a446dc6b989

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_Dict_Stab_cop_mono
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution (hle : D.𝔪 ≤ 𝔐) {ga : GL (Fin r) E} (h : ∀ i, Cong X 𝔐 (lin ga (D.β i)) (D.β i))
    {L : Lt E r} (hL : L ∈ D.lats) (hfix : ∀ u ∈ L, lin ga u ∈ L) {u : Fin r → E} (hu : u ∈ L) :
    lin ga u - u ∈ 𝔐 • L := by
  obtain ⟨-, t, ht, h3, h4⟩ := hL
  obtain ⟨s, hs, hN⟩ := nakayama X.Λ_fg D.β_span
  have ht' := cop_mono hle ht.of_mul_right_left
  refine mem_of_loc (sub_mem (hfix u hu) hu) le_rfl ?_
  have h1 : Submodule.span (𝓞 E) (Set.range D.β) ≤ (loc 𝔐 (𝔐 • X.Λ)).comap (lin ga - LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact cong_iff.1 (h i)
  have h2 := h1 (hN _ (h3 u hu))
  rw [Submodule.mem_comap, map_smul, map_smul] at h2
  obtain ⟨q, hq, h5⟩ := loc_loc ht' (loc_loc (cop_mono hle hs) h2)
  exact ⟨t * q, cop_mul ht' hq, by
    rw [mul_smul]; exact smul_map_mem LinearMap.id h4 h5⟩
end GlobalTheory.Dict.Stab
