-- Prove2me | Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:36:11.751623+00:00
-- url     : https://prove2.me/theorems/a6147265-cbe2-5cd6-8fee-679c0131d81e
-- title:
--   Sharp Poly
-- statement:
--   Definitions and structural lemmas for Sharp Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}
variable {n : ℕ} (e : Fin n × Fin n → σ)
def gDet : MvPolynomial σ K := (Matrix.of fun i j : Fin n => (X (e (i, j)) : MvPolynomial σ K)).det
variable {e}
end Formalism.L2.KerInert.SharpPolyP.Det
namespace Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}
abbrev pt (x : ι → Matrix (Fin a) (Fin a) ℂ) : ι × Fin a × Fin a → ℂ := fun k => x k.1 k.2.1 k.2.2
abbrev unpt (y : ι × Fin a × Fin a → ℂ) : ι → Matrix (Fin a) (Fin a) ℂ := fun τ α s => y (τ, α, s)
end Formalism.L2.KerInert.SharpPolyP


