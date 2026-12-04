-- Prove2me | Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:20.991699+00:00
-- url     : https://prove2.me/theorems/4a3fb1f7-a270-595e-8699-3eefec1a2705
-- title:
--   Minor Product Torus Weight Block Translates
-- statement:
--   Definitions and structural lemmas for Minor Product Torus Weight Block Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
def wt (τ : D.what₂.Tau) (s : FVar D m n →₀ ℕ) : ℕ := ∑ a : Fin m, ∑ j : Fin n, (a : ℕ) * s (τ, a, j)
def Filt (τ : D.what₂.Tau) (N : ℕ) (P : MvPolynomial (FVar D m n) ℂ) : Prop := ∀ s ∈ P.support, N ≤ wt τ s
noncomputable def subs (c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (FVar D m n) ℂ →ₐ[ℂ] MvPolynomial (FVar D m n) ℂ :=
  MvPolynomial.aeval (fun v : FVar D m n => ∑ b, c v.1 b v.2.1 • (MvPolynomial.X (v.1, b, v.2.2) : MvPolynomial (FVar D m n) ℂ))
noncomputable def mnr (τ : D.what₂.Tau) (p₀ k : ℕ) (r : Fin k → ℕ) : MvPolynomial (FVar D m n) ℂ :=
  (Matrix.of fun α β : Fin k => (varF τ (p₀ + β) (r α) : MvPolynomial (FVar D m n) ℂ)).det
def Good (τ : D.what₂.Tau) (p : ℕ) (P : MvPolynomial (FVar D m n) ℂ) (e : Fin m → ℕ) : Prop :=
  (∀ (c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (l : Fin m → ℂ), (∀ ρ, ρ ≠ τ → c ρ = 1) → c τ = Matrix.diagonal l →
    subs c P = (∏ a, l a ^ e a) • P) ∧
  ∀ c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ, (∀ ρ, ρ ≠ τ → c ρ = 1) →
    (∀ a b : Fin m, (b : ℕ) < p → p ≤ (a : ℕ) → c τ b a = 0) → Filt τ (∑ a : Fin m, (a : ℕ) * e a) (subs c P)
end GlobalTheory.MinorWeight


