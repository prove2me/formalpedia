-- Prove2me | solution 1 for GlobalTheory.KZ.GalCont.fix_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:35.092522+00:00
-- url     : https://prove2.me/submissions/28a34ac1-2525-41a3-a7ca-886fbc7a9138

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Theorems.hex_9b.hex_29.Thm_GlobalTheory_KZ_GalCont_adjoin_le_fix
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.GalCont
theorem _root_.solution (X : Tower Ω ε) (f : X.K) :
    ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) → X.gal s f = f := by
  classical
  obtain ⟨p, hp0, hpf⟩ := X.alg_j f
  obtain ⟨q, hq⟩ : ∃ q : Polynomial X.K, q = p.map (algebraMap (IntermediateField.adjoin Ω {X.jK}) X.K) := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := hq ▸ (Polynomial.map_ne_zero_iff (algebraMap (IntermediateField.adjoin Ω {X.jK}) X.K).injective).2 hp0
  have hqf : q.eval f = 0 := by
    rw [hq, Polynomial.eval_map_algebraMap]; exact hpf
  have hcoef : ∀ i, ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) →
      X.gal s (q.coeff i) = q.coeff i := by
    intro i
    rw [hq, Polynomial.coeff_map]
    exact adjoin_le_fix X (p.coeff i).2
  choose Ec hEc using hcoef
  have hex : ∀ g : X.K, g ≠ f → ∃ r, (X.exp g).coeff r ≠ (X.exp f).coeff r := by
    intro g hg
    by_contra h
    push_neg at h
    exact hg (exp_inj X (HahnSeries.ext (funext h)))
  choose rr hrr using hex
  let E1 : Finset Ω := q.support.biUnion Ec
  let E2 : Finset Ω := q.roots.toFinset.image
    (fun g => if h : g = f then 0 else (X.exp f).coeff (rr g h))
  refine ⟨E1 ∪ E2, fun s hs => ?_⟩
  have hmap : q.map (X.gal s).toRingHom = q := by
    ext i
    rw [Polynomial.coeff_map]
    by_cases hi : i ∈ q.support
    · exact hEc i s (fun x hx => hs x (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, hx⟩)))
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
  have hroot : X.gal s f ∈ q.roots := by
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
    have := Polynomial.eval₂_hom (X.gal s).toRingHom f (p := q)
    rw [← Polynomial.eval_map, hmap] at this
    simpa [hqf] using this
  by_contra hne
  have hmem : (X.exp f).coeff (rr _ hne) ∈ E2 :=
    Finset.mem_image.2 ⟨X.gal s f, Multiset.mem_toFinset.2 hroot, by rw [dif_neg hne]⟩
  apply hrr _ hne
  rw [X.gal_exp]
  exact hs _ (Finset.mem_union_right _ hmem)
end GlobalTheory.KZ.GalCont
