-- Prove2me | solution 1 for GlobalTheory.T.growthSobolev_cauchy_tendsto_smooth_limit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:43.852305+00:00
-- url     : https://prove2.me/submissions/d6c59ee6-da80-41b6-8a7f-ad4b033dea9f

import Mathlib
import Definitions.hex_1c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimit
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimitStatement
import Theorems.hex_56.hex_49.Thm_GlobalTheory_GrowthComplete_IsCauchy_exists_lim
import Theorems.hex_e5.hex_54.Thm_GlobalTheory_GrowthComplete_IsCauchy_hasDerivAt
import Theorems.hex_4a.hex_94.Thm_GlobalTheory_GrowthComplete_IsCauchy_locUnif
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_98.hex_cb.Thm_GlobalTheory_GrowthComplete_IsCauchy_rder
import Theorems.hex_76.hex_8a.Thm_GlobalTheory_GrowthComplete_IsCauchy_tendsto_size
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_Mem_AutSpace_linOnSm_RderC
import Theorems.hex_57.hex_38.Thm_GlobalTheory_Mem_DerClosed_mem_smFun_of_closed
import Theorems.hex_7b.hex_d6.Thm_GlobalTheory_Size_linOnSm_glWord
import Theorems.hex_46.hex_08.Thm_GlobalTheory_Size_wordSum_letter_le
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_2f.hex_88.Thm_P2M_GlobalTheory_GrowthComplete_map_sub__3cbdc6fef3c6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
theorem IsCauchy.continuous (h : IsCauchy θ N ψ) (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g))) :
    Continuous f := by
  obtain ⟨hA, -⟩ := id h
  exact (h.locUnif hf).continuous (Eventually.of_forall fun n => (hA n).1).frequently
end GlobalTheory.GrowthComplete
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
theorem IsCauchy.smooth (hθ : IsInfFam θ) (h : IsCauchy θ N ψ) (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g))) :
    f ∈ SmFun θ V := by
  have hcont : ∀ φ ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
      ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))}, Continuous φ := by
    rintro φ ⟨χ, hχ, hl⟩
    exact hχ.continuous hl
  have hder : ∀ φ ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
      ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))}, ∀ τ', ∀ X' ∈ lieAt V τ',
      ∃ φ' ∈ {φ : GA D V → ℂ | ∃ χ : ℕ → GA D V → ℂ, IsCauchy θ N χ ∧
        ∀ g, Tendsto (fun n => χ n g) atTop (𝓝 (φ g))},
        ∀ g, HasDerivAt (fun t : ℝ => φ (g * oneP θ V τ' X' t)) (φ' g) 0 := by
    rintro φ ⟨χ, hχ, hl⟩ τ' X' hX'
    obtain ⟨φ', hφ'⟩ := (hχ.rder hθ hX').exists_lim
    exact ⟨φ', ⟨_, hχ.rder hθ hX', hφ'⟩, hχ.hasDerivAt hθ hX' hl hφ'⟩
  exact GlobalTheory.Mem.DerClosed.mem_smFun_of_closed D θ hθ V _ hcont hder f ⟨ψ, h, hf⟩
end GlobalTheory.GrowthComplete
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
section Der
variable {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
theorem IsCauchy.tendsto_rder (hθ : IsInfFam θ) (h : IsCauchy θ N ψ) (hX : X ∈ lieAt V τ)
    (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g))) (g : GA D V) :
    Tendsto (fun n => Rder θ V τ X (ψ n) g) atTop (𝓝 (Rder θ V τ X f g)) := by
  obtain ⟨f', hf'⟩ := (h.rder hθ hX).exists_lim
  have hd := h.hasDerivAt hθ hX hf hf' g
  have e : Rder θ V τ X f g = f' g := hd.deriv
  rw [e]
  exact hf' g
end Der
end GlobalTheory.GrowthComplete
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
theorem IsCauchy.letter (hθ : IsInfFam θ) (h : IsCauchy θ N ψ) (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g)))
    (a : D.what₂.Tau × Fin V.rank × Fin V.rank) : (IsCauchy θ N fun n => glDer θ V a (ψ n)) ∧
      ∀ g, Tendsto (fun n => glDer θ V a (ψ n) g) atTop (𝓝 (glDer θ V a f g)) := by
  obtain ⟨h1, h2⟩ := GlobalTheory.SmoothAutCheck.parts_mem V a.1 (Matrix.single a.2.1 a.2.2 1)
  have e : ∀ φ : GA D V → ℂ, glDer θ V a φ =
      Rder θ V a.1 ((1 / 2 : ℂ) • (Matrix.single a.2.1 a.2.2 1 + conjAt V a.1 (Matrix.single a.2.1 a.2.2 1))) φ +
        Complex.I • Rder θ V a.1 ((1 / (2 * Complex.I)) •
          (Matrix.single a.2.1 a.2.2 1 - conjAt V a.1 (Matrix.single a.2.1 a.2.2 1))) φ := fun φ => rfl
  obtain ⟨hA1, -⟩ := id (h.rder hθ h1)
  obtain ⟨hA2, -⟩ := id (h.rder hθ h2)
  have hT : LinOnSm θ V (glDer θ V a) := GlobalTheory.Mem.AutSpace.linOnSm_RderC a.1 (Matrix.single a.2.1 a.2.2 1)
  refine ⟨h.map hT (fun n => ?_) (fun d => ⟨1, ENNReal.one_ne_top, fun φ _ => ?_⟩), fun g => ?_⟩
  · rw [e]
    exact (hA1 n).1.add (continuous_const.smul (hA2 n).1)
  · rw [one_mul]
    exact wordSum_letter_le (A := glDer θ V) (p := growthSize V N) d a φ
  · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (h.tendsto_rder hθ h1 hf g).add ((h.tendsto_rder hθ h2 hf g).const_mul _)
end GlobalTheory.GrowthComplete
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Words
variable {ι X : Type} (A : ι → X → X) (p : X → ℝ≥0∞)
end Words
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Words
variable {ι X : Type} (A : ι → X → X) (p : X → ℝ≥0∞)
end Words
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
theorem IsCauchy.word (hθ : IsInfFam θ) (h : IsCauchy θ N ψ) (hf : ∀ g, Tendsto (fun n => ψ n g) atTop (𝓝 (f g)))
    (l : List (D.what₂.Tau × Fin V.rank × Fin V.rank)) : (IsCauchy θ N fun n => wordAct (glDer θ V) l (ψ n)) ∧
      ∀ g, Tendsto (fun n => wordAct (glDer θ V) l (ψ n) g) atTop (𝓝 (wordAct (glDer θ V) l f g)) := by
  induction l with
  | nil =>
    simp only [wordAct_nil]
    exact ⟨h, hf⟩
  | cons a l ih =>
    simp only [wordAct_cons]
    exact ih.1.letter hθ ih.2 a
end GlobalTheory.GrowthComplete
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
namespace GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}
theorem complete : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (N : ℕ) (ψ : ℕ → GA D V → ℂ), (∀ n, Continuous (ψ n) ∧ ψ n ∈ GlobalTheory.Mem.AutSpace.SmFun θ V ∧ ∀ d, GlobalTheory.Size.growthSob θ V d N (ψ n) ≠ ⊤) → (∀ d, Filter.Tendsto (fun p : ℕ × ℕ => GlobalTheory.Size.growthSob θ V d N (ψ p.1 - ψ p.2)) Filter.atTop (nhds 0)) → ∃ f : GA D V → ℂ, Continuous f ∧ f ∈ GlobalTheory.Mem.AutSpace.SmFun θ V ∧ ∀ d, Filter.Tendsto (fun n => GlobalTheory.Size.growthSob θ V d N (ψ n - f)) Filter.atTop (nhds 0) := by
  intro D θ hθ V N ψ h1 h2
  have h : IsCauchy θ N ψ := by
    unfold IsCauchy
    exact ⟨h1, h2⟩
  obtain ⟨f, hf⟩ := h.exists_lim
  have hs : f ∈ SmFun θ V := h.smooth hθ hf
  refine ⟨f, h.continuous hf, hs, fun d => ?_⟩
  have key : ∀ l : List (D.what₂.Tau × Fin V.rank × Fin V.rank),
      Tendsto (fun n => growthSize V N (wordAct (glDer θ V) l (ψ n - f))) atTop (𝓝 0) := by
    intro l
    obtain ⟨hl1, hl2⟩ := h.word hθ hf l
    refine (hl1.tendsto_size hl2).congr fun n => ?_
    rw [GlobalTheory.GrowthComplete.map_sub' (linOnSm_glWord (θ := θ) l) (h1 n).2.1 hs]
  have hsum := tendsto_finsetSum (Finset.range (d + 1)) fun k _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin k → D.what₂.Tau × Fin V.rank × Fin V.rank)) fun a _ =>
      key (List.ofFn a)
  simp only [Finset.sum_const_zero] at hsum
  exact hsum
end GlobalTheory.GrowthComplete
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (N : ℕ) (ψ : ℕ → GA D V → ℂ), (∀ n, Continuous (ψ n) ∧ ψ n ∈ GlobalTheory.Mem.AutSpace.SmFun θ V ∧ ∀ d, GlobalTheory.Size.growthSob θ V d N (ψ n) ≠ ⊤) → (∀ d, Filter.Tendsto (fun p : ℕ × ℕ => GlobalTheory.Size.growthSob θ V d N (ψ p.1 - ψ p.2)) Filter.atTop (nhds 0)) → ∃ f : GA D V → ℂ, Continuous f ∧ f ∈ GlobalTheory.Mem.AutSpace.SmFun θ V ∧ ∀ d, Filter.Tendsto (fun n => GlobalTheory.Size.growthSob θ V d N (ψ n - f)) Filter.atTop (nhds 0) := by
  first | exact @GlobalTheory.GrowthComplete.complete | exact GlobalTheory.GrowthComplete.complete | (intros; apply GlobalTheory.GrowthComplete.complete <;> assumption)
