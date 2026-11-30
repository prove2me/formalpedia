-- Prove2me | solution 1 for GlobalTheory.Harm.rename_lap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:31:29.295235+00:00
-- url     : https://prove2.me/submissions/9a6036d5-dad0-4873-98aa-8989fc37c440

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Harm_halfRowEquiv_of_mem
import Theorems.hex_c8.hex_d0.Thm_GlobalTheory_Harm_halfRowEquiv_invol
import Theorems.hex_ca.hex_82.Thm_GlobalTheory_Harm_typeLetterEquiv_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]
namespace GlobalTheory.Harm
theorem _root_.solution {τ : ι} (h : Ψ τ) (i : Fin (dim τ)) (j : Fin (dim (σ τ)))
    (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    rename (typeLetterEquiv hσ hΨ hp hq n) (Formalism.L2.Pj.lap dim n K 1 τ (σ τ) i j P) =
      laplacian ⟨τ, h⟩ (i.cast (hp _ h)) (j.cast (hq _ h))
        (rename (typeLetterEquiv hσ hΨ hp hq n) P) := by
  have ex : ∀ b, typeLetterEquiv hσ hΨ hp hq n ⟨τ, i, b⟩ = xVar ⟨τ, h⟩ (i.cast (hp _ h)) b :=
    fun b => typeLetterEquiv_apply hσ hΨ hp hq (halfRowEquiv_of_mem hσ hΨ hp hq h i) b
  have ey : ∀ b, typeLetterEquiv hσ hΨ hp hq n ⟨σ τ, j, b⟩ = yVar ⟨τ, h⟩ (j.cast (hq _ h)) b :=
    fun b => typeLetterEquiv_apply hσ hΨ hp hq (halfRowEquiv_invol hσ hΨ hp hq h j) b
  rw [laplacian_apply]
  simp only [Formalism.L2.Pj.lap, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ex b, ← ey b, pderiv_rename (typeLetterEquiv hσ hΨ hp hq n).injective,
    pderiv_rename (typeLetterEquiv hσ hΨ hp hq n).injective]
end GlobalTheory.Harm
