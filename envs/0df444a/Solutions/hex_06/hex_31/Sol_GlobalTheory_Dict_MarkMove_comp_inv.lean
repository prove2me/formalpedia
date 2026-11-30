-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:17.277238+00:00
-- url     : https://prove2.me/submissions/6f6e8209-0778-43e8-a11a-4c6c54851d27

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
import Theorems.hex_48.hex_54.Thm_GlobalTheory_Dict_MarkMove_cSep_spec
import Theorems.hex_f7.hex_1c.Thm_GlobalTheory_Dict_MarkMove_modN_smul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}
namespace GlobalTheory.Dict.MarkMove
theorem _root_.solution (l : Geo.Tor.Level H) {L : Lt E r} {mk mk' : Dw.La →ₗ[𝓞 E] (Fin r → E)}
    (h : IsMark l L mk) {f f' : Dw.La →ₗ[𝓞 E] Dw.La}
    (h1 : ∀ a, f a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La))
    (h2 : ∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk a = mk' (f a) + l.M • u)
    (h1' : ∀ a, f' a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La))
    (h2' : ∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk' a = mk (f' a) + l.M • u) (a : Dw.La) :
    Dw.ModN l.M (f' (f a) - a) := by
  have hm : ∀ a, f' (f a) - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La) := fun a => by
    have := add_mem (h1' (f a)) (h1 a)
    rwa [sub_add_sub_cancel] at this
  have hc : cSep l • a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La) := Submodule.smul_mem_smul (cSep_spec l).1 trivial
  obtain ⟨u, hu, e⟩ := h2 _ hc
  obtain ⟨u', hu', e'⟩ := h2' (f (cSep l • a)) (by
    rw [map_smul]; exact Submodule.smul_mem_smul (cSep_spec l).1 trivial)
  obtain ⟨b, hb⟩ := h.inj _ (hm (cSep l • a)) ⟨-(u + u'), neg_mem (add_mem hu hu'), by
    rw [map_sub, e, e', smul_neg, smul_add]; abel⟩
  obtain ⟨b', hb'⟩ := modN_smul l l.prod (cSep_spec l).2 (hm a)
  refine ⟨b - b', ?_⟩
  rw [smul_sub, ← hb, ← hb', map_smul, map_smul, ← smul_sub, sub_smul, one_smul, sub_sub_cancel]
end GlobalTheory.Dict.MarkMove
