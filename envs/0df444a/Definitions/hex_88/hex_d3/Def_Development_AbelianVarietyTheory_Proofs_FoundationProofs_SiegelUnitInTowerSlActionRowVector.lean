-- Prove2me | Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:35:28.039192+00:00
-- url     : https://prove2.me/theorems/88d3fd1a-cad2-536b-9bcc-7f4c05c08013
-- title:
--   Siegel Unit In Tower Sl Action Row Vector
-- statement:
--   Definitions and structural lemmas for Siegel Unit In Tower Sl Action Row Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerSlActionRowVector.lean

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformationStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Theorems.hex_f6.hex_41.Thm_GlobalTheory_KZ_SiegelModel_an_injective
import Theorems.hex_27.hex_17.Thm_GlobalTheory_KZ_SiegelModel_germ_eq_of_eqOn
import Theorems.hex_e5.hex_ec.Thm_GlobalTheory_KZ_SiegelModel_isOpen_Hs
import Theorems.hex_fc.hex_f9.Thm_GlobalTheory_KZ_SiegelModel_mob_ofSL
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_KZ_SiegelModel_neBot_Hs
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_KZ_SiegelModel_sgC_coe
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_KZ_SiegelModel_sl_siegel
import Theorems.hex_1c.hex_19.Thm_GlobalTheory_T_siegelUnitInTower_an_eq_siegelUnitOnComplex
import Theorems.hex_3a.hex_0c.Thm_GlobalTheory_T_siegel_function_transformation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
namespace GlobalTheory.KZ.SiegelSL
theorem isOpen_Hs : IsOpen Hs := by
  show IsOpen {z : ℂ | 0 < z.im}
  exact isOpen_lt continuous_const Complex.continuous_im
theorem neBot_Hs : (Filter.codiscreteWithin Hs).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have hmem : (∅ : Set ℂ) ∈ Filter.codiscreteWithin Hs := h ▸ Filter.mem_bot
  rw [mem_codiscreteWithin] at hmem
  have hI : Complex.I ∈ Hs := by
    show (0 : ℝ) < Complex.I.im
    simp
  have h1 := hmem Complex.I hI
  rw [Set.sdiff_empty, Filter.disjoint_principal_right] at h1
  have h2 : Hs ∈ nhdsWithin Complex.I {Complex.I}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Hs.mem_nhds hI)
  have h3 := Filter.inter_mem h1 h2
  rw [Set.compl_inter_self] at h3
  simpa using Filter.nonempty_of_mem h3
theorem germ_eq_of_eqOn {φ ψ : ℂ → ℂ} (h : ∀ z ∈ Hs, φ z = ψ z) : (φ : Mero) = (ψ : Mero) := by
  apply Filter.Germ.coe_eq.2
  filter_upwards [Filter.self_mem_codiscreteWithin Hs] with z hz
  exact h z hz
theorem sgC_coe (c : ℕ) (x : Fin 2 → ℚ) (τ : ℍ) : sgC c x τ = sg c x τ := by
  simp [sgC, UpperHalfPlane.ofComplex_apply]
theorem mob_ofSL (γ : SL(2, ℤ)) (τ : ℍ) : mob (ofSL γ) τ = ((γ • τ : ℍ) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mob, ent, ofSL]
theorem an_injective {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε) :
    Function.Injective T.an := by
  have := neBot_Hs
  exact T.an.injective
theorem siegel_eq {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε) {c : ℕ} {x : Fin 2 → ℚ} {f : T.K}
    (hf : T.an f = ((sgC c x : ℂ → ℂ) : Mero)) : siegel T c x = f := by
  have hex : ∃ g : T.K, T.an g = ((sgC c x : ℂ → ℂ) : Mero) := ⟨f, hf⟩
  apply an_injective T
  rw [siegel, dif_pos hex, hex.choose_spec, hf]
theorem sl_siegel : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε) (c : ℕ)
    (x : Fin 2 → ℚ) (γ : SL(2, ℤ)), admitted c x → T.sl (ofSL γ) (siegel T c x) = siegel T c (act x γ) := by
  intro Ω _ _ _ ε T c x γ hx
  symm
  apply siegel_eq
  rw [T.an_sl _ _ _ (GlobalTheory.T.siegelUnitInTower_an_eq_siegelUnitOnComplex Ω ε T c x hx)]
  apply germ_eq_of_eqOn
  intro z hz
  have hτ : ((⟨z, hz⟩ : ℍ) : ℂ) = z := rfl
  rw [← hτ, mob_ofSL, sgC_coe, sgC_coe, GlobalTheory.T.siegel_function_transformation c x γ _ hx]
end GlobalTheory.KZ.SiegelSL
example : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε) (c : ℕ) (x : Fin 2 → ℚ) (γ : SL(2, ℤ)), admitted c x → T.sl (ofSL γ) (siegel T c x) = siegel T c (act x γ) := GlobalTheory.KZ.SiegelSL.sl_siegel


