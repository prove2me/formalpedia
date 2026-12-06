-- Prove2me | Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:02:02.86642+00:00
-- url     : https://prove2.me/theorems/fc5e8500-961e-5df6-8a0b-bf49887ddc12
-- title:
--   Mem Ord C
-- statement:
--   Definitions and structural lemmas for Mem Ord C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
namespace UpperTheory.V.Hi.Up
section Iso
variable {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : SmIrr H}
end Iso
section Pi
variable {σ : Type} [Finite σ] [DecidableEq σ] {G : σ → Type} [∀ v, Group (G v)] (I : ∀ v, Iwa (G v))
  {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (∀ v, G v) M)
end Pi
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
noncomputable def ordC {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (GL (Fin n) k) M) (c : ℕ)
    (φ : (glIwa k n).T →* ℂˣ) (μ : ℕ → ℂ) : Submodule ℂ M :=
  (glIwa k n).eig π c φ ⊓ ⨅ j : ℕ, ⨅ _ : j ≤ n, Module.End.eigenspace ((glIwa k n).uOp π (al k n j)) (μ j)
end Loc
end UpperTheory.V.Hi.Up


