-- Prove2me | Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:30.887518+00:00
-- url     : https://prove2.me/theorems/6db97edd-3c00-549d-ac6d-4d6f3e3d73f1
-- title:
--   Pds Eq Iterated FDeriv
-- statement:
--   Definitions and structural lemmas for Pds Eq Iterated FDeriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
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
open scoped ContDiff ComplexOrder
namespace Formalism.IndefR.Tow.SobPf.Avg
section Pds
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Pds
section Avg
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Kset (G s : Matrix (Fin n) (Fin n) ℂ) : Set (Fin n → Fin n → ℂ) := {k | Matrix.of k ∈ KAt G s}
def avgTerm (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (p : (Fin n → Fin n → ℂ) → ℂ) (w : H) {d : ℕ}
    (Xs : Fin d → Matrix (Fin n) (Fin n) ℂ) (t : Fin d → ℝ) (k : Fin n → Fin n → ℂ) : H :=
  p k • π (oneProd Xs t * Matrix.of k) w
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {w : H}
  (p : (Fin n → Fin n → ℂ) → ℂ)
variable {p}
end Avg
end Formalism.IndefR.Tow.SobPf.Avg
end


