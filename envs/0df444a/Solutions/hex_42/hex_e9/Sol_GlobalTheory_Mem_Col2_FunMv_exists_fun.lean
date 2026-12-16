-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.FunMv.exists_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:18.276315+00:00
-- url     : https://prove2.me/submissions/5b206b07-d385-41ca-a5b6-4ddc1e00b354

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_7a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeFunctionalsEqMovedLevelFunctionals
import Theorems.hex_15.hex_4a.Thm_GlobalTheory_Mem_Col2_FunMv_resL_spec
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_a7.Thm_Formalism_L2_Th1_F_EndoZ_T_unique
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_CharVal_MaxV_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorNormSquareBounds_IsTensorMap_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_Mem_Col2_DilPt_hasRes_lt_one
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_Mem_Col2_HasRes_unique
import Theorems.hex_e3.hex_06.Thm_GlobalTheory_Mem_Col2_Reside_ker_of_prime
import Theorems.hex_54.hex_92.Thm_GlobalTheory_Mem_Col2_TC_StdP_unique
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_Mem_Dil_fT_kill
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_ThetaConj_CjF_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FunMv
open GlobalTheory.Mem.Dil GlobalTheory.Mem.Col2.DilPt
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.FunMv
theorem _root_.solution (hLb : IsBase S π) (hv : (T : 𝓞 F) ∈ v.asIdeal) (hP : P.under (𝓞 F) = v)
    (hw : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → w = P ∨ w = conjPrime₂ P)
    (h2 : π ∉ P.asIdeal ^ 2) (h3 : π ∉ (conjPrime₂ P).asIdeal)
    (hk : ∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)),
      t'.1 = Formalism.UG.inclE (F := F) (v.adicCompletion F) (π : E) • t.1 → S.fT v hv t' = 0)
    (hT : T.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = T) (r : Fin n) (hr : r.1 + 1 = n) :
    ∃ ι₀ : S.fM v hv →+ 𝓞 E ⧸ P.asIdeal, ∀ s c, HasRes P (psi v P hP (s.1 r)) c → ι₀ (S.fT v hv s) = c := by
  classical
  set ψ := resL hLb hP h3 r with hψ
  have hle : ∀ x, ψ x = 0 → S.fT v hv x = 0 := fun x hx => by
    have h := resL_spec hLb hP h3 r x
    rw [← hψ, hx] at h
    exact fT_kill hLb hv hP hw h2 h3 hk r hr x (hasRes_lt_one h)
  have hne : ∃ a, (S.fT v hv).toAddMonoidHom a ≠ 0 := by
    by_contra H
    push_neg at H
    exact S.fT_ne v hv (LinearMap.ext H)
  have hker : ∀ x, S.fT v hv x = 0 → ψ x = 0 := fun x hx =>
    GlobalTheory.Mem.Col2.Reside.ker_of_prime (S.fT v hv).toAddMonoidHom ψ (hcard ▸ hT) hne hle x hx
  have hsurj : Function.Surjective (S.fT v hv) := by
    haveI : Fact (Nat.card (S.fM v hv)).Prime := ⟨(S.fM_card v hv).symm ▸ hT⟩
    rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card (S.fT v hv).toAddMonoidHom.range with h | h
    · exfalso
      obtain ⟨a, ha⟩ := hne
      have : (S.fT v hv).toAddMonoidHom a ∈ (S.fT v hv).toAddMonoidHom.range := ⟨a, rfl⟩
      rw [h] at this
      exact ha this
    · intro m
      have : m ∈ (S.fT v hv).toAddMonoidHom.range := by rw [h]; trivial
      obtain ⟨a, ha⟩ := this
      exact ⟨a, ha⟩
  let g := Function.surjInv hsurj
  have hg : ∀ m, S.fT v hv (g m) = m := Function.surjInv_eq hsurj
  refine ⟨{ toFun := fun m => ψ (g m), map_zero' := ?_, map_add' := ?_ }, fun s c hc => ?_⟩
  · refine hker _ ?_
    rw [hg]
  · intro m m'
    rw [← sub_eq_zero, ← map_add, ← map_sub]
    refine hker _ ?_
    rw [map_sub, map_add, hg, hg, hg, sub_self]
  · show ψ (g (S.fT v hv s)) = c
    have e : ψ (g (S.fT v hv s)) = ψ s := by
      rw [← sub_eq_zero, ← map_sub]
      refine hker _ ?_
      rw [map_sub, hg, sub_self]
    rw [e]
    exact (resL_spec hLb hP h3 r s).unique hc
end GlobalTheory.Mem.Col2.FunMv
