-- Prove2me | solution 1 for GlobalTheory.TamOne.coe_latLoc_eq_locLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:09.920404+00:00
-- url     : https://prove2.me/submissions/ef676ded-a278-467a-ac1b-f9694178cbae

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
import Theorems.hex_de.hex_70.Thm_GlobalTheory_TamOne_algebraMap_locAlg_tmul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_44.hex_0e.Thm_GlobalTheory_SelfDualGenus_locEmb_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.TamOne
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin r → E))
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ((latLoc (maximalRealSubfield E) Λ v : Submodule _ _) :
        Set (Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) =
      (GlobalTheory.SelfDualGenus.locLattice v Λ : Set (Fin r → GlobalTheory.SelfDualGenus.LocAlg v)) := by
  apply Set.Subset.antisymm
  · intro z hz
    have hz' : z ∈ AddSubgroup.closure {y : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E |
        ∃ a ∈ v.adicCompletionIntegers (maximalRealSubfield E), ∃ x ∈ Λ,
          y = fun i => a ⊗ₜ[maximalRealSubfield E] x i} := hz
    refine (AddSubgroup.closure_le (K := (GlobalTheory.SelfDualGenus.locLattice v Λ).toAddSubgroup)).2 ?_ hz'
    rintro _ ⟨a, ha, x, hx, rfl⟩
    have e : (fun i => a ⊗ₜ[maximalRealSubfield E] x i : Fin r → GlobalTheory.SelfDualGenus.LocAlg v) =
        (⟨a, ha⟩ : v.adicCompletionIntegers (maximalRealSubfield E)) •
          (fun i => GlobalTheory.SelfDualGenus.locEmb v (x i)) := by
      funext i
      rw [Pi.smul_apply, Algebra.smul_def, algebraMap_locAlg_tmul, GlobalTheory.SelfDualGenus.locEmb_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · intro z hz
    change z ∈ GlobalTheory.SelfDualGenus.locLattice v Λ at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨1, one_mem _, x, hx, rfl⟩
    | zero => exact zero_mem (latLoc (maximalRealSubfield E) Λ v)
    | add x y _ _ hx hy => exact (latLoc (maximalRealSubfield E) Λ v).add_mem hx hy
    | smul c x _ hx =>
      have := (latLoc (maximalRealSubfield E) Λ v).smul_mem
        (⟨(c : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E] ((1 : 𝓞 E) : E),
          tmul_mem_intLoc c.2 1⟩ : intLoc (maximalRealSubfield E) E v) hx
      have e : c • x = (⟨(c : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E] ((1 : 𝓞 E) : E),
          tmul_mem_intLoc c.2 1⟩ : intLoc (maximalRealSubfield E) E v) • x := by
        funext i
        rw [Pi.smul_apply, Algebra.smul_def, algebraMap_locAlg_tmul]
        rfl
      rw [e]
      exact this
end GlobalTheory.TamOne
