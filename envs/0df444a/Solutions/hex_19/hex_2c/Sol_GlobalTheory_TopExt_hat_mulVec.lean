-- Prove2me | solution 1 for GlobalTheory.TopExt.hat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:45:21.447848+00:00
-- url     : https://prove2.me/submissions/a076286a-92a8-4f0b-ae6c-d8b50312e4ea

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ιf" => inclE (F := F) (E := E) (Formalism.L2.Herm.Af F)
local notation "hat" => Formalism.L2.Herm.hatL (F := F) (E := E)
theorem solution {p q : ℕ} (N : Matrix (Fin p) (Fin q) E) {Λ : Submodule (𝓞 E) (Fin q → E)}
    {Λ' : Submodule (𝓞 E) (Fin p → E)} (h : ∀ y ∈ Λ, N *ᵥ y ∈ Λ') {v} (hv : v ∈ hat Λ) :
    N.map ιf *ᵥ v ∈ hat Λ' := by
  refine Submodule.span_induction (p := fun v _ => N.map ιf *ᵥ v ∈ hat Λ') ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.subset_span ⟨N *ᵥ x, h x hx, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, map_sum]
  · rw [Matrix.mulVec_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add]; exact add_mem hx hy
  · intro s x _ hx
    have : N.map ιf *ᵥ (s • x) = s • (N.map ιf *ᵥ x) := by
      rw [Subring.smul_def, Subring.smul_def, Matrix.mulVec_smul]
    rw [this]
    exact Submodule.smul_mem _ s hx
