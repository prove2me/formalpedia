-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:50.129203+00:00
-- url     : https://prove2.me/submissions/6116ee40-913c-4d82-8a08-ed2d24abbdce

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
import Theorems.hex_f5.hex_c8.Thm_UpperTheory_Lit_Full_EmbCusp_exists_mk
import Theorems.hex_dd.hex_3c.Thm_UpperTheory_Lit_Full_EmbCusp_exists_minimal
import Theorems.hex_e0.hex_08.Thm_UpperTheory_Lit_Full_EmbCusp_NoProper_sub
import Theorems.hex_a9.hex_22.Thm_UpperTheory_Lit_Full_EmbCusp_NoProper_central
import Theorems.hex_f8.hex_2e.Thm_UpperTheory_Lit_Full_EmbCusp_exists_sub_le
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_CompanionTheory_CuspNotInd_isSupercuspidal_of_isCuspidal
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_CuspCoef_isSupercuspidal_of_isCuspidal
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_UnitaryLieComplexification_exists_mk
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_16.hex_ec.Thm_GroundTheory_Automorphic_Parabolic_isCompl_isotypicPart_isotypicKernel
import Theorems.hex_19.hex_dd.Thm_GroundTheory_Automorphic_Parabolic_isotypicKernel_stable
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_mem_isotypicKernel
import Theorems.hex_f4.hex_b7.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_le_isotypicKernel
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GroundTheory.Automorphic.Parabolic (isotypicKernel isotypicPart mem_isotypicKernel)
namespace UpperTheory.Lit.Full.EmbCusp
theorem _root_.solution {G V Y W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W] {d : ℕ}
    (ψ : GL (Fin d) k →* G) (hψ : Continuous ψ)
    (hdec : ∀ g, ∃ (h : GL (Fin d) k) (g' : G), g = ψ h * g' ∧ ∀ x, ψ x * g' = g' * ψ x)
    {A : Representation ℂ (GL (Fin d) k) W} (hA : A.IsIrreducible) (hAc : IsCuspidal A)
    {ω : GL (Fin d) k → ℂ} (hω : GroundTheory.Automorphic.Parabolic.HasCentralChar A ω)
    {τ : Representation ℂ G Y} (hτ : τ.IsIrreducible)
    (hτω : ∀ z ∈ Subgroup.center (GL (Fin d) k), ∀ y, τ (ψ z) y = ω z • y)
    (hAτ : IsSubquotient A (τ.comp ψ : Representation ℂ (GL (Fin d) k) Y))
    {μ : Representation ℂ G V} (hμ : IsSmooth μ) (hl : HasFiniteLength μ) (h : IsSubquotient τ μ) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ν : Representation ℂ G U) (f : μ.IntertwiningMap ν),
      ν.IsIrreducible ∧ Function.Surjective f ∧
        IsSubquotient A (ν.comp ψ : Representation ℂ (GL (Fin d) k) U) := by
  obtain ⟨K, hK, hn⟩ := exists_minimal hl h
  obtain ⟨p, hp, -⟩ := exists_mk K
  generalize subQuot ⊤ K = μ' at hK hn p hp
  generalize_proofs at *
  have hl' : HasFiniteLength μ' := IsFiniteLength.of_surjective hl
    (f := Representation.IntertwiningMap.equivLinearMapAsModule μ μ' p) hp
  have hs' : IsSmooth (μ'.comp ψ : Representation ℂ (GL (Fin d) k) _) :=
    isSmooth_comp ((IsSubquotient.of_surjective p hp).isSmooth hμ) ψ hψ
  have hω' : GroundTheory.Automorphic.Parabolic.HasCentralChar (μ'.comp ψ : Representation ℂ (GL (Fin d) k) _) ω := by
    intro z hz v
    refine hn.central hτ hl' hK (ψ z) (fun g => ?_) _ (hτω z hz) v
    obtain ⟨x, g', rfl, hg'⟩ := hdec g
    rw [mul_assoc, ← hg', ← mul_assoc, ← map_mul, Subgroup.mem_center_iff.1 hz x, map_mul, mul_assoc]
  haveI := hA
  have hsc := GlobalTheory.CompanionTheory.CuspNotInd.isSupercuspidal_of_isCuspidal hAc
  let N : Subrepresentation μ' := ⟨isotypicKernel A (μ'.comp ψ), fun g v hv => by
    obtain ⟨x, g', rfl, hg'⟩ := hdec g
    rw [map_mul, Module.End.mul_apply]
    refine GroundTheory.Automorphic.Parabolic.isotypicKernel_stable (ρ := μ'.comp ψ) x (mem_isotypicKernel.2 fun F => ?_)
    let T : Representation.IntertwiningMap (μ'.comp ψ) (μ'.comp ψ) := ⟨μ' g', fun y => by
      show μ' g' * μ' (ψ y) = μ' (ψ y) * μ' g'
      rw [← map_mul, ← map_mul, hg']⟩
    exact mem_isotypicKernel.1 hv (F.comp T)⟩
  have hN : N = ⊥ := by
    by_contra hN
    let ι : Representation.IntertwiningMap (N.toRepresentation.comp ψ) (μ'.comp ψ) :=
      ⟨N.toSubmodule.subtype, fun _ => rfl⟩
    obtain ⟨S, f, hf, hS⟩ := exists_sub_le ι N.toSubmodule.injective_subtype
      (hAτ.trans (SupportUnique.isSubquotient_comp (hn.sub hτ hK N hN) ψ))
    refine GroundTheory.Automorphic.Parabolic.not_surjective_of_le_isotypicKernel hAc.1 hsc hω hs' hω' S
      (fun v hv => ?_) f hf
    obtain ⟨u, rfl⟩ := hS v hv
    exact u.2
  have hE : isotypicPart A (μ'.comp ψ) = ⊤ := by
    have h1 := GroundTheory.Automorphic.Parabolic.isCompl_isotypicPart_isotypicKernel hAc.1 hsc hω hs' hω'
    have h2 : isotypicKernel A (μ'.comp ψ) = ⊥ := congrArg Subrepresentation.toSubmodule hN
    rw [h2] at h1
    exact eq_top_of_isCompl_bot h1
  haveI := ((hasFiniteLength_iff_wellFounded μ').1 hl').1
  have hne : (⊥ : Subrepresentation μ') ≠ ⊤ := by
    intro hbt
    obtain ⟨S, f, hf⟩ := hK
    haveI := nontrivial_of_irreducible hτ
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    obtain ⟨v, rfl⟩ := hf y
    have h1 : v.1 ∈ (⊥ : Subrepresentation μ').toSubmodule := by rw [hbt]; trivial
    exact hy (by rw [show v = 0 from Subtype.ext h1, map_zero])
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subrepresentation μ')).resolve_left hne
  obtain ⟨q, hq, hqM⟩ := exists_mk M
  refine ⟨_, _, _, subQuot ⊤ M, q.comp p, isIrreducible_subQuot hM.covBy_top, hq.comp hp, ?_⟩
  by_contra hcon
  refine hM.1 (top_le_iff.1 fun v _ => ?_)
  have h1 : isotypicPart A (μ'.comp ψ) ≤ M.toSubmodule := by
    refine iSup_le fun t => ?_
    rintro _ ⟨w, rfl⟩
    rcases Representation.IsIrreducible.injective_or_eq_zero ((compMap q ψ).comp t) with h2 | h2
    · exact absurd (.of_injective _ h2) hcon
    · exact (hqM _).1 (congrArg (fun F : A.IntertwiningMap ((subQuot ⊤ M).comp ψ) => F w) h2)
  exact h1 (hE ▸ Submodule.mem_top)
end UpperTheory.Lit.Full.EmbCusp
