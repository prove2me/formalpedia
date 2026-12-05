-- Prove2me | Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
-- name    : WeilConjectures_Etale_AdicCompletionFlatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:01.246005+00:00
-- url     : https://prove2.me/theorems/feea9b07-7a01-58bc-98b5-63330b8fc89b
-- title:
--   A noetherianity criterion by adic completion
-- statement:
--   Let $S$ be a ring and $J\subseteq S$ a finitely generated ideal with $S/J$ noetherian.
--   - The $J$-adic completion $\hat S$ is noetherian (`isNoetherianRing_adicCompletion`).
--   - If $J$ lies in the Jacobson radical and $\hat S$ is flat over $S$, then $S$ is noetherian (`isNoetherianRing_of_flat_adicCompletion`).
--   - Variant used for strict henselizations: the same conclusion from finite-level approximations by flat algebras (`isNoetherianRing_of_forall_fin`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_AdicCompletionFlat`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tags 05GH and 06LJ; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms
import Definitions.hex_9d.hex_c7.Def_WeilConjectures_Etale_HomogeneousInitialFormsHeavy
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A noetherianity criterion by adic completion -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

section Completion

open AdicCompletion

variable {S : Type u} [CommRing S] (J : Ideal S)

theorem isNoetherianRing_adicCompletion (hJ : J.FG) [IsNoetherianRing (S ⧸ J)] :
    IsNoetherianRing (AdicCompletion J S) := by
  have := isAdicComplete_adicCompletion J hJ
  have e : AdicCompletion J S ⧸ J.map (algebraMap S (AdicCompletion J S)) ≃+* S ⧸ J :=
    (Ideal.quotEquivOfEq (ker_evalOneₐ_eq_map J hJ).symm).trans
      (RingHom.quotientKerEquivOfSurjective (evalOneₐ_surjective J))
  have : IsNoetherianRing (AdicCompletion J S ⧸ J.map (algebraMap S (AdicCompletion J S))) :=
    isNoetherianRing_of_ringEquiv _ e.symm
  exact isNoetherianRing_of_isAdicComplete (J.map (algebraMap S (AdicCompletion J S))) (hJ.map _)

theorem isNoetherianRing_of_flat_adicCompletion (hJ : J.FG) (hjac : J ≤ Ideal.jacobson ⊥)
    [IsNoetherianRing (S ⧸ J)] [Module.Flat S (AdicCompletion J S)] : IsNoetherianRing S := by
  have hT := isNoetherianRing_adicCompletion J hJ
  have hff : Module.FaithfullyFlat S (AdicCompletion J S) := by
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun 𝔪 h𝔪 htop ↦ ?_⟩
    obtain ⟨M0, hM0, hle⟩ := Ideal.exists_le_maximal 𝔪 h𝔪
    have hJM : J ≤ M0 := hjac.trans (sInf_le ⟨bot_le, hM0⟩)
    have h1 : (1 : AdicCompletion J S) ∈ 𝔪 • (⊤ : Submodule S (AdicCompletion J S)) := by
      rw [htop]
      exact Submodule.mem_top
    let e : AdicCompletion J S →ₗ[S] S ⧸ J := (evalOneₐ J).toLinearMap
    have h2 : e 1 ∈ 𝔪 • (⊤ : Submodule S (S ⧸ J)) := by
      have := Submodule.mem_map_of_mem (f := e) h1
      rw [Submodule.map_smul''] at this
      have hle : 𝔪 • Submodule.map e ⊤ ≤ 𝔪 • (⊤ : Submodule S (S ⧸ J)) :=
        smul_mono_right _ le_top
      exact hle this
    have he1 : e 1 = 1 := map_one (evalOneₐ J)
    rw [he1, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h2
    have htop' : 𝔪.map (algebraMap S (S ⧸ J)) = ⊤ := (Ideal.eq_top_iff_one _).mpr h2
    have hsup : 𝔪 ⊔ J = ⊤ := by
      have := congrArg (Ideal.comap (Ideal.Quotient.mk J)) htop'
      rwa [Ideal.Quotient.algebraMap_eq,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
    exact hM0.ne_top (eq_top_iff.mpr (hsup ▸ sup_le hle hJM))
  have : IsNoetherian (AdicCompletion J S) (AdicCompletion J S ⊗[S] S) :=
    isNoetherian_of_linearEquiv (TensorProduct.AlgebraTensorModule.rid S
      (AdicCompletion J S) (AdicCompletion J S)).symm
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat this

end Completion

variable {S : Type u} [CommRing S] (J : Ideal S)

theorem isNoetherianRing_of_forall_fin (hJ : J.FG) (hjac : J ≤ Ideal.jacobson ⊥)
    [IsNoetherianRing (S ⧸ J)]
    (h : ∀ (l : ℕ) (s : Fin l → S), ∃ (B : Type u) (_ : CommRing B) (ψ : B →+* S)
      (b : Fin l → B), (∀ i, ψ (b i) = s i) ∧
        ((algebraMap S (AdicCompletion J S)).comp ψ).Flat) :
    IsNoetherianRing S :=
  have := flat_of_forall_fin h
  isNoetherianRing_of_flat_adicCompletion J hJ hjac

end WeilConjectures.Etale.HenselNoeth


