-- Prove2me | solution 1 for GlobalTheory.PlaceBallNormLemmas.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:46.274501+00:00
-- url     : https://prove2.me/submissions/d6dadb99-30e2-4c50-bd31-145392883a12

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_93.hex_29.Thm_GlobalTheory_PlaceBallNormLemmas_denseRange_of_isAlgClosed
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_PlaceBallNormLemmas_norm_aut
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_PlaceBallNormLemmas_continuous_aut
import Theorems.hex_33.hex_7c.Thm_GlobalTheory_PlaceBallNormLemmas_exists_aut
import Theorems.hex_b9.hex_99.Thm_GlobalTheory_PlaceBallNormLemmas_compl_fin
import Theorems.hex_6b.hex_96.Thm_GlobalTheory_PlaceBallNormLemmas_mem_fix
import Theorems.hex_6d.hex_0c.Thm_GlobalTheory_PlaceBallNormLemmas_mem_dec
import Theorems.hex_72.hex_06.Thm_GlobalTheory_PlaceBallNormLemmas_exists_res
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CNorm_mem_fix
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.PlaceBallNormLemmas
theorem _root_.solution [IsAlgClosure E Ω] (j : Ω →+* PadicAlgCl l) :
    ∃ e : ↥(compl (j.comp (algebraMap E Ω))).fixingSubgroup ≃* ↥(ReciprocityTheory.Gal.Dec (F := E) (ring j)),
      Continuous e ∧ Continuous e.symm ∧
      ∀ σ x, (σ.1 : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (j x) = j (((e σ).1 : Ω ≃ₐ[E] Ω) x) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  haveI := compl_fin (j.comp (algebraMap E Ω))
  have hd := denseRange_of_isAlgClosed j
  set K := compl (j.comp (algebraMap E Ω)) with hK
  choose r hr using fun σ : ↥K.fixingSubgroup => exists_res (E := E) j σ ((mem_fix _ _).1 σ.2)
  let R : ↥K.fixingSubgroup →* (Ω ≃ₐ[E] Ω) := MonoidHom.mk' r fun a b => AlgEquiv.ext fun x => j.injective (by
    rw [← hr, AlgEquiv.mul_apply, ← hr, ← hr]; rfl)
  have hRc : Continuous R := by
    refine continuous_of_continuousAt_one R ?_
    rw [ContinuousAt, map_one]
    intro s hs
    obtain ⟨F, hF, hs⟩ := (krullTopology_mem_nhds_one_iff E Ω s).1 hs
    let b := Module.finBasis E F
    have ho : ∀ᶠ σ : ↥K.fixingSubgroup in nhds 1, ∀ i, (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (j (b i)) = j (b i) := by
      refine Filter.eventually_all.2 fun i => ?_
      exact ((stabilizer_isOpen_of_isIntegral (K := ℚ_[l]) (j (b i))).preimage continuous_subtype_val).mem_nhds
        (show (1 : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) ∈ MulAction.stabilizer _ (j (b i)) from one_mem _)
    refine Filter.mem_map.2 (Filter.mem_of_superset ho fun σ hσ => hs ?_)
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have hl : (r σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
      b.ext fun i => j.injective ((hr σ _).symm.trans (hσ i))
    exact LinearMap.congr_fun hl ⟨y, hy⟩
  let R' : ↥K.fixingSubgroup →* ↥(ReciprocityTheory.Gal.Dec (F := E) (ring j)) :=
    R.codRestrict _ fun σ => (mem_dec j _).2 fun x => by
      change ‖j (r σ x)‖ = _
      rw [← hr, norm_aut]
  have hbij : Function.Bijective R' := by
    refine ⟨fun a b hab => Subtype.ext (AlgEquiv.ext fun x => ?_), fun g => ?_⟩
    · have hab' : r a = r b := congrArg Subtype.val hab
      refine congrFun (hd.equalizer (continuous_aut a.1) (continuous_aut b.1) (funext fun y => ?_)) x
      change a.1 (j y) = b.1 (j y)
      rw [hr, hr, hab']
    · obtain ⟨σ, hσ⟩ := exists_aut (j.comp (g.1 : Ω →+* Ω)) j hd ((mem_dec j _).1 g.2)
      refine ⟨⟨σ, (mem_fix _ _).2 fun x => (hσ _).trans (congrArg j (g.1.commutes x))⟩,
        Subtype.ext (AlgEquiv.ext fun x => j.injective ?_)⟩
      exact (hr _ x).symm.trans (hσ x)
  have hc : Continuous (MulEquiv.ofBijective R' hbij) := hRc.subtype_mk _
  haveI : CompactSpace ↥K.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K).isCompact
  exact ⟨MulEquiv.ofBijective R' hbij, hc,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (MulEquiv.ofBijective R' hbij).toEquiv) hc, hr⟩
end GlobalTheory.PlaceBallNormLemmas
