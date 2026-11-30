-- Prove2me | Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:23:09.207583+00:00
-- url     : https://prove2.me/theorems/346c8740-880d-50dd-9166-d9dc92ddcd80
-- title:
--   Fn Def C
-- statement:
--   Definitions and structural lemmas for Fn Def C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FnDefC.lean

import Definitions.hex_77.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable {σ : c.F →+* ℂ}
open Classical in

def letCol (U : Unf Xo c σ r) (k : U.Comp)
    (hmP : ∀ τ', relab c σ τ' ∈ (U.X k).Ψ → Dw.mult τ' + (U.X k).p0 ≤ r)
    (hmQ : ∀ τ', relab c σ τ' ∉ (U.X k).Ψ → conjEmb (relab c σ τ') ∈ (U.X k).Ψ ∧ Dw.mult τ' ≤ (U.X k).p0)
    (b : Σ τ' : E →+* ℂ, Fin (Dw.mult τ')) : (U.X k).Ψ × Fin r :=
  if h : relab c σ b.1 ∈ (U.X k).Ψ then
    (⟨_, h⟩, ⟨(U.X k).p0 + b.2, by have := hmP _ h; have := b.2.isLt; omega⟩)
  else (⟨_, (hmQ _ h).1⟩, ⟨(U.X k).p0 - 1 - b.2, by have := (hmQ _ h).2; have := b.2.isLt; have := (U.X k).p0_le; omega⟩)
open Classical in

def aCol (U : Unf Xo c σ r) (a : (E →+* ℂ) × ℕ → ℕ) (k : U.Comp) (τ : (U.X k).Ψ) (j : Fin r) : ℝ :=
  if (U.X k).p0 ≤ (j : ℕ) then (a (Function.invFun (relab c σ) τ.1, (j : ℕ) - (U.X k).p0) : ℝ)
  else -(a (Function.invFun (relab c σ) (conjEmb τ.1), (U.X k).p0 - 1 - (j : ℕ)) : ℝ)
def nCol (U : Unf Xo c σ r) (n : ℕ) (k : U.Comp) (j : Fin r) : ℝ :=
  if (U.X k).p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℝ) else -((n / 2 : ℕ) : ℝ)
end Formalism.L2.Pj


