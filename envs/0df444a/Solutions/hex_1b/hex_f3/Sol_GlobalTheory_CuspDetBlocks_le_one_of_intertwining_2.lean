-- Prove2me | solution 2 for GlobalTheory.CuspDetBlocks.le_one_of_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:12.639566+00:00
-- url     : https://prove2.me/submissions/03249e14-9a77-47fc-95d2-a69e9656231c

import Mathlib
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CuspDetBlocks_exists_isGeneric_subrep
import Theorems.hex_1e.hex_4a.Thm_GlobalTheory_CuspDetBlocks_piTensor_detRep_mulSingle
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a0.hex_5e.Thm_GlobalTheory_Published_GenericityGL_block_le_one
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_Whittaker_IsGeneric_of_surjective
import Theorems.hex_b4.hex_d0.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_multiProd_9338b2387cd0
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CuspDetBlocks
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep GlobalTheory.Whittaker
namespace GlobalTheory.CuspDetBlocks
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (x x' : ℕ) (τ : GlobalTheory.CuspRep.CuspSub E (x + x'))
    (w : HeightOneSpectrum (𝓞 E)) (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.Published.GenericityGL →
    GlobalTheory.SmGL.IsSmoothChar χ₁ → GlobalTheory.SmGL.IsSmoothChar χ₂ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Q : Representation ℂ (GL (Fin (x + x')) (w.adicCompletion E)) V),
      GlobalTheory.SmGL.IsSubquotient Q (GlobalTheory.SmGL.prod₂ (GlobalTheory.SmGL.detRep (Fin x) χ₁) (GlobalTheory.SmGL.detRep (Fin x') χ₂)) →
      ∀ f : Q.IntertwiningMap (τ.locRep w), f ≠ 0 → x ≤ 1 ∧ x' ≤ 1 := by
  intro E _ _ _ x x' τ w χ₁ χ₂ H h₁ h₂ V _ _ Q hQ f hf
  let S : Subrepresentation (τ.locRep w) := ⟨LinearMap.range f.toLinearMap, by
    rintro g _ ⟨v, rfl⟩
    exact ⟨Q g v, f.isIntertwining _ _ g v⟩⟩
  have hS : S.toSubmodule ≠ ⊥ := fun h => hf (by
    have h' := LinearMap.range_eq_bot.1 h
    ext1
    first | exact h' | exact LinearMap.congr_fun h' _)
  obtain ⟨ψ, hc, h1, hg⟩ := exists_isGeneric_subrep τ w S hS
  have hSQ : IsSubquotient S.toRepresentation Q :=
    .of_surjective ⟨f.toLinearMap.rangeRestrict, fun g =>
      LinearMap.ext fun v => Subtype.ext (f.isIntertwining _ _ g v)⟩ (LinearMap.surjective_rangeRestrict _)
  let d : Fin 2 → ℕ := ![x, x']
  let χ : Fin 2 → (w.adicCompletion E)ˣ →* ℂˣ := ![χ₁, χ₂]
  let π : ∀ a : Fin 2, Representation ℂ (GL (Fin (d a)) (w.adicCompletion E)) ℂ :=
    fun a => detRep (Fin (d a)) (χ a)
  have hd : ∑ a, d a = d 0 + d 1 := Fin.sum_univ_two d
  obtain ⟨φ⟩ := GlobalTheory.LocGL.nonempty_prod₂_equiv_multiProd hd π
  have hs : IsSubquotient S.toRepresentation (parInd (stdBlocks d hd) (piTensor π)) :=
    (hSQ.trans hQ).trans (.of_injective φ.toIntertwiningMap φ.toLinearEquiv.injective)
  have hχ : ∀ a, IsSmoothChar (χ a) := fun a => by
    fin_cases a
    exacts [h₁, h₂]
  have hρ : IsSmooth (piTensor π) :=
    isSmooth_piTensor fun a => (isSmooth_ofChar_iff _).2 (hχ a).detChar
  have hb := fun a => H.block_le_one hc h1 (stdBlocks d hd) hρ hs hg a
    (fun u hu v => piTensor_detRep_mulSingle d χ a u hu v)
  exact ⟨hb 0, hb 1⟩
end GlobalTheory.CuspDetBlocks
