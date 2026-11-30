-- Prove2me | solution 1 for GlobalTheory.HilbertNinety.sumMap_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:07.313947+00:00
-- url     : https://prove2.me/submissions/2cdb6a8c-e149-4583-8b18-9fd860eecff4

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_HilbertNinety_tw_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
namespace GlobalTheory.HilbertNinety
theorem _root_.solution (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B)
    {ι : Type} [Fintype ι] (b : Module.Basis ι F F')
    (hbij : Function.Bijective (fun v : ι → LinearMap.ker (tw s B hB δ hδ - 1) => ∑ i, b i • (v i : B))) :
    Function.Injective (sumMap s B (keyP s B δ) b) ∧
      ∀ y ∈ B, ∃ v, sumMap s B (keyP s B δ) b v = y := by
  have hker : ∀ w : B, w ∈ LinearMap.ker (tw s B hB δ hδ - 1) ↔
      (w : Matrix (Fin n) (Fin n) F').map s * ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') = w := by
    intro w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply, ← tw_apply s B hB δ hδ w]
    exact Subtype.ext_iff
  let toK : keyP s B δ → LinearMap.ker (tw s B hB δ hδ - 1) := fun p =>
    ⟨⟨p, p.2.1⟩, (hker _).2 p.2.2⟩
  have hcoe : ∀ v : ι → keyP s B δ,
      (((∑ i, b i • ((toK (v i) : LinearMap.ker (tw s B hB δ hδ - 1)) : B)) : B) : Matrix (Fin n) (Fin n) F') =
        sumMap s B (keyP s B δ) b v := by
    intro v
    simp [toK, sumMap]
  refine ⟨fun v w h => ?_, fun y hy => ?_⟩
  · have h2 : (fun i => toK (v i)) = (fun i => toK (w i)) := by
      apply hbij.1
      apply Subtype.ext
      simp only
      rw [hcoe v, hcoe w, h]
    funext i
    have := congrFun h2 i
    apply Subtype.ext
    have := congrArg (fun z : LinearMap.ker (tw s B hB δ hδ - 1) => ((z : B) : Matrix (Fin n) (Fin n) F')) this
    simpa [toK] using this
  · obtain ⟨u, hu⟩ := hbij.2 ⟨y, hy⟩
    refine ⟨fun i => ⟨((u i : B) : Matrix (Fin n) (Fin n) F'), (u i : B).2, (hker _).1 (u i).2⟩, ?_⟩
    have := congrArg (fun z : B => (z : Matrix (Fin n) (Fin n) F')) hu
    simpa [sumMap] using this
end GlobalTheory.HilbertNinety
