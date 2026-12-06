-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.Bridge.exists_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:35.96327+00:00
-- url     : https://prove2.me/submissions/ef723849-701a-4828-b6aa-71536c423746

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Theorems.hex_f1.hex_96.Thm_PositivityTheory_Pf1_CLGD_Bridge_normal_subgroupOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
variable {G : Type*} [Group G]
namespace PositivityTheory.Pf1.CLGD.Bridge
theorem _root_.solution {U V : Subgroup G} (hUV : U ≤ V) (hc : ⁅V, V⁆ ≤ U) (hn0 : U.relIndex V ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpn : p ∣ U.relIndex V) :
    ∃ W : Subgroup G, U ≤ W ∧ W ≤ V ∧ U.relIndex W = p ∧ W.relIndex V * p = U.relIndex V := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : (U.subgroupOf V).Normal := normal_subgroupOf hUV le_rfl hc
  have : (U.subgroupOf V).FiniteIndex := ⟨hn0⟩
  have hcard : Nat.card (↥V ⧸ U.subgroupOf V) = U.relIndex V := (Subgroup.index_eq_card _).symm
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := ↥V ⧸ U.subgroupOf V) p (hcard ▸ hpn)
  set W' : Subgroup ↥V := (Subgroup.zpowers q).comap (QuotientGroup.mk' (U.subgroupOf V)) with hW'
  have hUW : U ≤ W'.map V.subtype := by
    intro u hu
    refine ⟨⟨u, hUV hu⟩, ?_, rfl⟩
    show QuotientGroup.mk' (U.subgroupOf V) ⟨u, hUV hu⟩ ∈ Subgroup.zpowers q
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr ((Subgroup.mem_subgroupOf).mpr hu)]
    exact Subgroup.one_mem _
  refine ⟨W'.map V.subtype, hUW, Subgroup.map_subtype_le _, ?_, ?_⟩
  · have hidx : (W'.map V.subtype).relIndex V = (Subgroup.zpowers q).index := by
      rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective V.subtype_injective,
        hW', Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have h1 : (Subgroup.zpowers q).index * p = U.relIndex V := by
      rw [← hq, ← Nat.card_zpowers, Subgroup.index_mul_card, hcard]
    have h2 := Subgroup.relIndex_mul_relIndex U (W'.map V.subtype) V hUW (Subgroup.map_subtype_le _)
    rw [hidx] at h2
    have hm : (Subgroup.zpowers q).index ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact hn0 h1.symm
    have : U.relIndex (W'.map V.subtype) * (Subgroup.zpowers q).index = p * (Subgroup.zpowers q).index := by
      rw [h2, ← h1, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm) this
  · rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective V.subtype_injective,
      hW', Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), ← hq, ← Nat.card_zpowers,
      Subgroup.index_mul_card, hcard]
end PositivityTheory.Pf1.CLGD.Bridge
