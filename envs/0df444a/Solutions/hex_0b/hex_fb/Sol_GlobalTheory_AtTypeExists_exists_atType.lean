-- Prove2me | solution 1 for GlobalTheory.AtTypeExists.exists_atType
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:21.963297+00:00
-- url     : https://prove2.me/submissions/3fdf8e2f-eaad-4e7d-b45e-6e6400cc5457

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Theorems.hex_ff.hex_df.Thm_GlobalTheory_AtTypeExists_exists_compl
import Theorems.hex_a1.hex_ed.Thm_GlobalTheory_AtTypeExists_intAt_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c9.hex_cf.Thm_GlobalTheory_SymTieExists_exists_tie
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (s : ℕ), P.1 ∈ Pr.vGs → R.m = s + 2 → cst.Ok → cst.sharp = true → R.m ≤ cst.A → (∀ a, IntAt P.1 a → cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) → ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 → ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k) (S : SymData k s R.k), AtType Ch sel mu cst σ₀ P ι S := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P s hP hs hok hsh hA hpsi hq
  letI := GlobalTheory.LocalData.complRel P.1
  haveI := GlobalTheory.LocalData.isLocalField P.1
  obtain ⟨ϖ, hc, hu⟩ := exists_compl P.1 hq
  have hne : psi0P Ch P.1 ≠ 1 := fun h => by
    have h1 := hpsi 1 ((intAt_iff P.1 1).2 (by simp))
    rw [h, one_div] at h1
    exact hok.psi_ne P (by simpa using h1)
  obtain ⟨ρ, rfl⟩ : ∃ ρ, s = 2 * ρ := by
    obtain ⟨b, hb⟩ := R.m_even
    exact ⟨b - 1, by omega⟩
  obtain ⟨S, hS⟩ := GlobalTheory.SymTieExists.exists_tie X.E X.K (P.1.adicCompletion X.E) P.1 (qOf P.1) _ ϖ σ₀ (psi0P Ch P.1)
    (chiP Ch P.1) ρ R.k hc hu hne
  exact ⟨_, _, _, _, inferInstance, _, S, hP, hs, hok, hsh, hA, hpsi, hS⟩
