-- Prove2me | Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:39.958202+00:00
-- url     : https://prove2.me/theorems/c56529f9-480a-56ee-94fd-82873a057b1b
-- title:
--   Total Degree Bind Le
-- statement:
--   Definitions and structural lemmas for Total Degree Bind Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/TotalDegreeBindLe.lean

import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
namespace Formalism.IndefR.Tow.SobPf
namespace KFin
variable {n : ℕ}
def KS (G s : Matrix (Fin n) (Fin n) ℂ) : Set (Fin n → Fin n → ℂ) := {k | Matrix.of k ∈ KAt G s}
section Int
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Int
abbrev Var (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def subst (A : Matrix (Fin n) (Fin n) ℂ) : Var n → MvPolynomial (Var n) ℂ
  | Sum.inl ij => ∑ l, MvPolynomial.C (A ij.1 l) * MvPolynomial.X (Sum.inl (l, ij.2))
  | Sum.inr ij => ∑ l, MvPolynomial.C (starRingEnd ℂ (A ij.1 l)) * MvPolynomial.X (Sum.inr (l, ij.2))
def Mon (n N : ℕ) : Set (Var n →₀ ℕ) := {m | (m.sum fun _ e => e) ≤ N}
end KFin
end Formalism.IndefR.Tow.SobPf
end


