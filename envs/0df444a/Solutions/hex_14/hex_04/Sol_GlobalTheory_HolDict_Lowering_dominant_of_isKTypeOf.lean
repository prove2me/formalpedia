-- Prove2me | solution 1 for GlobalTheory.HolDict.Lowering.dominant_of_isKTypeOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:36:32.3512+00:00
-- url     : https://prove2.me/submissions/801a6d08-9f0b-4329-8705-d11036bdc684

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_HolDict_Lowering_cone_nonneg
import Theorems.hex_dd.hex_71.Thm_GlobalTheory_HolDict_Lowering_kset_sub
import Theorems.hex_54.hex_d8.Thm_GlobalTheory_HolDict_Lowering_sum_root_mul
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_HolDict_Lowering_tor_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool} {σ : Mt n → (H →L[ℂ] H)}
theorem solution (hσ : IsURepOn (UJset ε) σ) {μ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : IsKTypeOf ε σ μ S) (i j : Fin n) (hij : i < j) (h : ε i = ε j) : μ j ≤ μ i := by
  obtain ⟨_, hK, -, ⟨u, huS, hu0, hu⟩, hd⟩ := hS
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  let g : Mt n := (1 : Mt n).submatrix s id
  have hgd : ∀ d : Fin n → ℂ, Matrix.diagonal d * g = g * Matrix.diagonal (d ∘ s) := by
    intro d
    ext a b
    simp only [g, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.one_apply,
      Function.comp]
    split_ifs with hab
    · rw [← hab]; simp [s]
    · simp
  have hεs : ∀ a, ε (s a) = ε a := by
    intro a
    simp only [s, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  have hg : g ∈ Kset ε := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      simp [g, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    · unfold Formalism.REAL.Jm
      rw [hgd]
      congr 2
      funext a
      simp [hεs]
  have hw : IsWtOn (Kset ε) σ (μ ∘ s) (σ g u) := by
    intro θ hθ
    have h1 := hσ.1.2 _ (kset_sub hθ) _ (kset_sub hg)
    have h2 := hσ.1.2 _ (kset_sub hg) _ (kset_sub (tor_mem ε (θ ∘ s)))
    rw [hgd] at h1
    have h3 : (σ (tor θ)).comp (σ g) = (σ g).comp (σ (tor (θ ∘ s))) := h1.symm.trans h2
    have h4 := congrArg (fun T : H →L[ℂ] H => T u) h3
    simp only [ContinuousLinearMap.comp_apply] at h4
    rw [h4, hu (θ ∘ s) (tor_mem ε _), map_smul]
    congr 4
    rw [← Equiv.sum_comp s]
    simp [s]
  have hne : σ g u ≠ 0 := by
    intro h0
    have := hσ.2.1 g (kset_sub hg) u
    rw [h0, norm_zero] at this
    exact hu0 (norm_eq_zero.1 this.symm)
  obtain ⟨co, hco, hc⟩ := hd _ _ (hK g hg u huS) hne hw
  have h1 := cone_nonneg ε co hco (fun k => -((k : ℕ) : ℝ)) (by
    intro a b hab _
    have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab.le
    linarith)
  have h2 : μ - μ ∘ s = (μ i - μ j) • root i j := by
    funext k
    simp only [s, root, Pi.sub_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Equiv.swap_apply_def]
    have := hij.ne
    split_ifs with h1 h2 h3
    · exact absurd (h1.symm.trans h2) this
    · rw [h1]; ring
    · rw [h3]; ring
    · ring
  rw [← hc, h2] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h1
  rw [sum_root_mul i j (fun k => -((k : ℕ) : ℝ))] at h1
  have h3 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  by_contra hlt
  push Not at hlt
  nlinarith
