-- Prove2me | Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:05:30.599664+00:00
-- url     : https://prove2.me/theorems/c3571b17-b0ce-5b73-b980-7fd090a088ab
-- title:
--   One Entry Mem
-- statement:
--   Definitions and structural lemmas for One Entry Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/OneEntryMem.lean

import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
section Gen
variable {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ}
def ent (k : Fin N' × Fin N) (z : n → Fin N' → Fin N → ℂ) : n → ℂ := fun τ => z τ k.1 k.2
def setE (z : n → Fin N' → Fin N → ℂ) (k : Fin N' × Fin N) (w : n → ℂ) : n → Fin N' → Fin N → ℂ :=
  fun τ i j => if (i, j) = k then w τ else z τ i j
def repl (a : n → ℂ) (s : Finset (Fin N' × Fin N)) (z : n → Fin N' → Fin N → ℂ) : n → Fin N' → Fin N → ℂ :=
  fun τ i j => if (i, j) ∈ s then a τ else z τ i j
end Gen
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J


