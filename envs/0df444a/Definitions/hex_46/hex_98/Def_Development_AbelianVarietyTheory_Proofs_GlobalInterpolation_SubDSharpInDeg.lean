-- Prove2me | Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:43.677711+00:00
-- url     : https://prove2.me/theorems/4698bea9-1f4e-533a-a7ac-7ceb8bd8807e
-- title:
--   Sub DSharp In Deg
-- statement:
--   Definitions and structural lemmas for Sub DSharp In Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
namespace GlobalTheory.JetDeg
variable {K : Type} [Field K] {ι : Type} [DecidableEq ι] {a b : ℕ}
def posW (a : ℕ) (τ : ι) : ι × Fin a × Fin a → ℕ := fun v => if v.1 = τ then 1 else 0
def derW (a b : ℕ) (τ : ι) : (ι × Fin b × Fin b) ⊕ DVar ι a b → ℕ :=
  Sum.elim (fun _ => 0) fun k => if k.1 = τ then 1 else 0
variable [Fintype ι]
end GlobalTheory.JetDeg
end


