-- Prove2me | solution 1 for GlobalTheory.topologicalKrullDim_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:51:12.336149+00:00
-- url     : https://prove2.me/submissions/13eb8ce9-266f-41c8-a352-1c65dcc6ffc1

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {s t : Set T} (hs : IsClosed s) (ht : IsClosed t)
    (h : ∀ x ∈ s, ∃ y ∈ t, y ∉ s ∧ y ⤳ x) :
    topologicalKrullDim s + 1 ≤ topologicalKrullDim t := by
  have hst : s ⊆ t := fun x hx => have ⟨_, hy, _, hyx⟩ := h x hx; hyx.mem_closed ht hy
  have hi : Topology.IsInducing (Set.inclusion hst) := (Topology.IsEmbedding.inclusion hst).isInducing
  have key : ∀ Z : IrreducibleCloseds s, ∃ Z' : IrreducibleCloseds t,
      IrreducibleCloseds.map _ hi.continuous Z < Z' := by
    intro Z
    have := hs.isClosedEmbedding_subtypeVal.quasiSober
    obtain ⟨x, hx⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
    obtain ⟨y, hy, hys, hyx⟩ := h x x.2
    refine ⟨⟨closure {⟨y, hy⟩}, isIrreducible_singleton.closure, isClosed_closure⟩, ?_, fun hle => ?_⟩
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨z, hz, rfl⟩
      exact specializes_iff_mem_closure.1 ((subtype_specializes_iff _ _).2
        (hyx.trans ((subtype_specializes_iff _ _).1 (hx.specializes hz))))
    · have hc : IsClosed (Subtype.val ⁻¹' s : Set t) := hs.preimage continuous_subtype_val
      exact hys (closure_minimal (t := Subtype.val ⁻¹' s) (by rintro _ ⟨z, -, rfl⟩; exact z.2) hc
        (hle (subset_closure rfl)))
  rcases isEmpty_or_nonempty (IrreducibleCloseds s) with _ | hne
  · rw [topologicalKrullDim, Order.krullDim_eq_bot, WithBot.bot_add]
    exact bot_le
  choose g hg using key
  have : Nonempty (IrreducibleCloseds t) := hne.map g
  rw [topologicalKrullDim, topologicalKrullDim, Order.krullDim_eq_iSup_height_of_nonempty,
    Order.krullDim_eq_iSup_height_of_nonempty, ← WithBot.coe_one, ← WithBot.coe_add,
    WithBot.coe_le_coe, ENat.iSup_add]
  refine iSup_le fun Z => le_iSup_of_le (g Z) (le_trans ?_ (Order.height_add_one_le (hg Z)))
  gcongr
  exact Order.height_le_height_apply_of_strictMono _
    (IrreducibleCloseds.map_strictMono_of_isInducing hi) Z
end GlobalTheory
