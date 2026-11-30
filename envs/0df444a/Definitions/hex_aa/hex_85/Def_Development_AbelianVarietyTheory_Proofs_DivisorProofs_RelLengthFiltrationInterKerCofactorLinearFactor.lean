-- Prove2me | Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:19.902381+00:00
-- url     : https://prove2.me/theorems/aa852d69-fac5-5ef6-9f93-65d955d885eb
-- title:
--   Rel Length Filtration Inter Ker Cofactor Linear Factor
-- statement:
--   Definitions and structural lemmas for Rel Length Filtration Inter Ker Cofactor Linear Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelLengthFiltrationInterKerCofactorLinearFactor.lean

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
namespace GlobalTheory.HerbCore
variable {C : Type} [Field C] (v : AddValuation C (WithTop ℝ)) {S : Type} [Fintype S] [DecidableEq S]
  (a : S → Int0 v) {N : ℕ} (Fil : Submodule (RS a) (Fin N → RS a))
def compSpan (s : S) : Submodule C (Fin N → C) :=
  Submodule.span C ((fun (x : Fin N → Int0 v) (i : Fin N) => (x i : C)) ''
    (eigQuot a Fil s : Set (Fin N → Int0 v)))
abbrev CompProd (τ : S) : Type := ∀ s : {s // s ≠ τ}, compSpan v a Fil s
def compMap (τ : S) : filKer a Fil τ →ₗ[Int0 v] CompProd v a Fil τ where
  toFun x s := ⟨fun i => ((ev a s.1 ((x : Fin N → RS a) i) : Int0 v) : C),
    Submodule.subset_span ⟨comp a N s.1 x, ⟨x, x.2.1, rfl⟩, rfl⟩⟩
  map_add' x y := by
    funext s; apply Subtype.ext; funext i; simp
  map_smul' c x := by
    funext s; apply Subtype.ext; funext i
    simp [Algebra.smul_def, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
    exact Or.inl rfl
def diagMul (τ : S) : CompProd v a Fil τ →ₗ[C] CompProd v a Fil τ :=
  LinearMap.pi fun s => ((a s.1 : C) - (a τ : C)) • LinearMap.proj s
end GlobalTheory.HerbCore
noncomputable section
namespace GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
theorem mulR_apply (r : RS a) (x : Fin N → RS a) : mulR a N r x = r • x := rfl
theorem mulR_mem_filKer (τ : S) {x : Fin N → RS a} (hx : x ∈ filKer a Fil τ) :
    mulR a N (lin a τ) x ∈ filKer a Fil τ := by
  rw [filKer, Submodule.mem_inf] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [mulR_apply]; exact Fil.smul_mem _ h1
  · rw [LinearMap.mem_ker] at h2 ⊢
    rw [mulR_apply] at h2
    rw [mulR_apply, mulR_apply, smul_smul, mul_comm, ← smul_smul, h2, smul_zero]
end GlobalTheory.HerbCore
noncomputable section
namespace GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
end GlobalTheory.HerbCore
noncomputable section
namespace GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
end GlobalTheory.HerbCore
noncomputable section
namespace GlobalTheory.HerbCore
end GlobalTheory.HerbCore


