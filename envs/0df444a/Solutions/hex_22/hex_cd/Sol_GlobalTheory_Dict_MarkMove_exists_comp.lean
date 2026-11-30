-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.exists_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:33.518123+00:00
-- url     : https://prove2.me/submissions/75987884-b9e3-49f8-9617-a5d6f38019fe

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
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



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
    (h : IsMark l L mk) (h' : IsMark l L mk') :
    ∃ f : Dw.La →ₗ[𝓞 E] Dw.La, (∀ a, f a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La)) ∧
      ∀ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk a = mk' (f a) + l.M • u := by
  haveI := Dw.proj
  set P : Submodule (𝓞 E) Dw.La := Mfr l • ⊤ with hP
  set K : Submodule (𝓞 E) (Fin r → E) := L.map (LinearMap.lsmul (𝓞 E) (Fin r → E) (l.M : 𝓞 E)) with hK
  have hKm : ∀ v, v ∈ K ↔ ∃ u ∈ L, v = l.M • u := fun v => by
    simp only [hK, Submodule.mem_map, LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul, eq_comm]
  let G : P →ₗ[𝓞 E] ((Fin r → E) ⧸ K) := K.mkQ ∘ₗ mk' ∘ₗ P.subtype
  let F : Dw.La →ₗ[𝓞 E] ((Fin r → E) ⧸ K) := cSep l • (K.mkQ ∘ₗ mk)
  have hF : ∀ a, F a ∈ LinearMap.range G := fun a => by
    obtain ⟨a', ha', u, hu, e⟩ := h'.surj (cSep l • mk a) (Submodule.smul_mem_smul (cSep_spec l).1 (h.mem a))
    refine ⟨⟨a', ha'⟩, ?_⟩
    change K.mkQ (mk' a') = cSep l • K.mkQ (mk a)
    rw [← map_smul, e, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact (hKm _).2 ⟨-u, neg_mem hu, by simp⟩
  obtain ⟨f0, hf0⟩ := Module.projective_lifting_property G.rangeRestrict (F.codRestrict _ hF)
    G.surjective_rangeRestrict
  have hf : ∀ a, ∃ u ∈ L, mk' (f0 a) - cSep l • mk a = l.M • u := fun a => by
    have : G (f0 a) = F a := congrArg Subtype.val (LinearMap.congr_fun hf0 a)
    change K.mkQ (mk' (f0 a)) = cSep l • K.mkQ (mk a) at this
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    exact (hKm _).1 this
  refine ⟨P.subtype ∘ₗ f0 - (cSep l - 1) • LinearMap.id, fun a => ?_, fun a ha => ?_⟩
  · have : ((P.subtype ∘ₗ f0 - (cSep l - 1) • LinearMap.id : Dw.La →ₗ[𝓞 E] Dw.La) a) - a =
        (f0 a : Dw.La) - cSep l • a := by
      simp [sub_smul]; abel
    rw [this]
    exact sub_mem (f0 a).2 (Submodule.smul_mem_smul (cSep_spec l).1 trivial)
  · obtain ⟨u, hu, e⟩ := hf a
    obtain ⟨b, hb⟩ := modN_smul l l.prod (cSep_spec l).2 ha
    refine ⟨-u + (mk' b - mk b), add_mem (neg_mem hu) (sub_mem (h'.mem b) (h.mem b)), ?_⟩
    change mk a = mk' ((f0 a : Dw.La) - (cSep l - 1) • a) + _
    have e2 : cSep l • mk a - mk a = l.M • mk b := by
      rw [← map_nsmul, ← hb, map_smul, sub_smul, one_smul]
    rw [hb, map_sub, map_nsmul, smul_add, smul_neg, smul_sub, ← e, ← e2]
    abel
end GlobalTheory.Dict.MarkMove
