-- Prove2me | Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
-- name    : Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:54:10.567327+00:00
-- url     : https://prove2.me/theorems/bfb52e54-3f60-52ec-a3be-bb7496146ed6
-- title:
--   Kernel St
-- statement:
--   Definitions and structural lemmas for Kernel St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HaarFundamentalDomain/KernelSt.lean

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker
def KernelSt : Prop :=
  ∀ (D : D7) (S T : HSp D) (C : Ctx S T), 4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank → ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ B, C.IsB B → ∀ f', C.IsBase Lv B f' → ∀ (m : ℕ) (Q : Fin m → MvPolynomial (FVar D T.rank S.rank) ℂ), C.IsFam Q → ∀ (ν : Measure (GA D S)) (𝓖 : Set (GA D S)), ν.IsHaarMeasure → IsFundamentalDomain (GQ S) 𝓖 ν → ∀ g₁ g₂ : GA D T, ν 𝓖 ≠ ⊤ ∧ IntegrableOn (fun h => ∑ j, om (h, g₁) (C.fvec B (C.uVec Lv hn f') (Q j)) 0 * conj (om (h, g₂) (C.fvec B (C.uVec Lv hn f') (Q j)) 0)) 𝓖 ν ∧ HasSum (fun γ : GQ T => ((ν 𝓖).toReal : ℂ) * ∑ j, ipO μ 𝓕 (om (1, g₁) (C.fvec B (C.uVec Lv hn f') (Q j))) (om (1, γ.1 * g₂) (C.fvec B (C.uVec Lv hn f') (Q j)))) (∫ h in 𝓖, ∑ j, om (h, g₁) (C.fvec B (C.uVec Lv hn f') (Q j)) 0 * conj (om (h, g₂) (C.fvec B (C.uVec Lv hn f') (Q j)) 0) ∂ν)
def SizeSt : Prop :=
  ∀ (D : D7) (S T : HSp D) (C : Ctx S T), 4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank → ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ B, C.IsB B → ∀ f', C.IsBase Lv B f' → ∀ (m : ℕ) (Q : Fin m → MvPolynomial (FVar D T.rank S.rank) ℂ), C.IsFam Q → ∀ ν : Measure (GA D T), ν.IsHaarMeasure → Integrable (fun g : GA D T => ‖∑ j, ipO μ 𝓕 (om (1, g) (C.fvec B (C.uVec Lv hn f') (Q j))) (C.fvec B (C.uVec Lv hn f') (Q j))‖) ν ∧ ((∀ f, C.IsTh f → ∀ w, Continuous fun g : GA D T => om (1, g) f w) → Integrable (fun g : GA D T => ∑ j, ipO μ 𝓕 (om (1, g) (C.fvec B (C.uVec Lv hn f') (Q j))) (C.fvec B (C.uVec Lv hn f') (Q j))) ν)
def MassSt : Prop :=
  ∀ (D : D7) (S T : HSp D) (C : Ctx S T), 4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank → ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ B, C.IsB B → ∀ f', C.IsBase Lv B f' → ∀ (m : ℕ) (Q : Fin m → MvPolynomial (FVar D T.rank S.rank) ℂ), C.IsFam Q → ∃ (A θ₀ : ℝ) (b : Lt D.host.E T.rank → ℝ), 0 ≤ A ∧ θ₀ < 1 ∧ (∀ L, 0 ≤ b L) ∧ b C.X.Λ = 1 ∧ (∀ L, L ∉ Lv.lats → b L = 0) ∧ Summable (fun L : {L // L ≠ C.X.Λ} => b L.1) ∧ ∑' L : {L // L ≠ C.X.Λ}, b L.1 ≤ θ₀ ∧ ∀ a ∈ GinfC T, ‖∑ j, ipO μ 𝓕 (om (1, a) (C.fvec B (C.uVec Lv hn f') (Q j))) (C.fvec B (C.uVec Lv hn f') (Q j))‖ = A * ‖kern C.X C.hr C.idx (fun j => C.toH (Q j)) (C.xB (C.mvB a B)) (C.xB B)‖ ∧ ∀ g ∈ GfC T, ∀ L : Lt D.host.E T.rank, L.FG → IsMov (fmt T g) C.X.Λ L → ‖∑ j, ipO μ 𝓕 (om (1, a * g) (C.fvec B (C.uVec Lv hn f') (Q j))) (C.fvec B (C.uVec Lv hn f') (Q j))‖ ≤ b L * ‖∑ j, ipO μ 𝓕 (om (1, a) (C.fvec B (C.uVec Lv hn f') (Q j))) (C.fvec B (C.uVec Lv hn f') (Q j))‖
end GlobalTheory.Ker


