-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLaws.hasSatake_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:58.915276+00:00
-- url     : https://prove2.me/submissions/cfad5f81-c1e0-419b-af7f-538377b879c0

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsBorelSphRevInv
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_69.hex_af.Thm_GlobalTheory_CuspRep_ParLaws_val_diagU
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CuspRep_ParLaws_borelChar_apply
import Theorems.hex_56.hex_02.Thm_GlobalTheory_CuspRep_ParLaws_law_iff
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_LGrp_nabs_eq_zpow
import Theorems.hex_bc.hex_4f.Thm_GlobalTheory_SatakeFlip_invRevT_mem_borel
import Theorems.hex_2e.hex_2e.Thm_GlobalTheory_SatakeFlip_inv_diag_mul
import Theorems.hex_38.hex_cd.Thm_GlobalTheory_SatakeFlip_ord_inv_eq_neg
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip
open GlobalTheory.Mem.Chr hiding HChar
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLaws
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CuspRep.ParLaws
theorem _root_.solution {j : k' →+* k} (hc : Continuous j) (hj : Function.Surjective j)
    (hv : ∀ x, valuation k' x ≤ 1 → valuation k (j x) ≤ 1)
    (ho : ∀ x, ord k (Units.map j.toMonoidHom x) = ord k' x) (hq : resCard k = resCard k')
    {π : Representation ℂ (GL (Fin n) k) V} {α : Fin n → ℂˣ} (h : HasSatake π α) :
    HasSatake (π.comp (flip j n) : Representation ℂ (GL (Fin n) k') V) fun i => (α i.rev)⁻¹ := by
  have hB : ∀ b : borel k' (Fin n), flip j n b ∈ borel k (Fin n) := fun b =>
    invRevT_mem_borel ((mem_borel _).2 fun a c h => (congrArg j ((mem_borel _).1 b.2 a c h)).trans (map_zero j))
  have hχ : ∀ b : borel k' (Fin n), borelChar k α ⟨_, hB b⟩ = borelChar k' (fun i => (α i.rev)⁻¹) b := fun b => by
    rw [borelChar_apply, borelChar_apply]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    have e : diagU ⟨_, hB b⟩ i = (Units.map j.toMonoidHom (diagU b i.rev))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
      change (diagU ⟨_, hB b⟩ i : k) * j (diagU b i.rev : k') = 1
      rw [val_diagU, val_diagU, ← map_one j, ← inv_diag_mul b.2 i.rev, map_mul]
      rfl
    rw [e, ord_inv_eq_neg, ho, Fin.revPerm_apply, Fin.rev_rev, _root_.zpow_neg, _root_.inv_zpow, map_inv]
    congr 1
    have e2 : ((((n : ℤ) - 1 - 2 * ((i.rev : Fin n) : ℕ) : ℤ) : ℂ) / 2) = -((((n : ℤ) - 1 - 2 * (i : ℕ) : ℤ) : ℂ) / 2) := by
      rw [← neg_div, ← Int.cast_neg]
      have := i.2
      rw [Fin.val_rev]
      congr 2
      omega
    rw [e2, absPow_neg, MonoidHom.inv_apply, _root_.inv_inj]
    ext
    rw [val_absPow, val_absPow, GlobalTheory.LGrp.nabs_eq_zpow, GlobalTheory.LGrp.nabs_eq_zpow, ho, hq]
  refine ⟨isIrreducible_comp h.1 _ (flip_surjective hj), ?_, (isSubquotient_comp h.2.2 _).trans ?_⟩
  · obtain ⟨v, h1, h0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
    refine (Submodule.ne_bot_iff _).2 ⟨v, fun x => h1 ⟨flip j n x, invRevT_mem_KO ?_⟩, h0⟩
    obtain ⟨a1, a2⟩ := (GlobalTheory.SplitFlip.mem_KO_iff _).1 x.2
    exact (GlobalTheory.SplitFlip.mem_KO_iff _).2 ⟨fun a b => hv _ (a1 a b), fun a b => hv _ (a2 a b)⟩
  · refine .of_injective ⟨⟨⟨fun f => ⟨⟨f.1.1 ∘ flip j n, (law_iff _ _).2 fun b g => ?_⟩,
      mem_smoothPart_of_nhds (Filter.mem_of_superset ((IsOpen.preimage (continuous_flip hc) f.2).mem_nhds ?_)
        fun g hg => Subtype.ext (funext fun x => ?_))⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun g => ?_⟩ fun f f' e => ?_
    · rw [← hχ, Function.comp_apply, map_mul]
      exact (law_iff α _).1 f.1.2 ⟨_, hB b⟩ _
    · change ind _ _ (flip j n 1) f.1 = f.1
      rw [map_one, map_one]
      rfl
    · exact (congrArg f.1.1 (map_mul (flip j n) x g)).trans (congrFun (congrArg Subtype.val hg) _)
    · exact LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun x => (congrArg f.1.1 (map_mul (flip j n) x g)).symm))
    · refine Subtype.ext (Subtype.ext (funext fun x => ?_))
      obtain ⟨x, rfl⟩ := flip_surjective hj x
      exact congrFun (congrArg (fun z => z.1.1) e) x
end GlobalTheory.CuspRep.ParLaws
