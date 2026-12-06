-- Prove2me | Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:52.759849+00:00
-- url     : https://prove2.me/theorems/9692fc2b-cab6-500a-94e5-8e6d342c97d2
-- title:
--   Antiholomorphic Extremal Negative First
-- statement:
--   Definitions and structural lemmas for Antiholomorphic Extremal Negative First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead.AntiHol
def flipFun {n : ℕ} (q : ℕ) (c : Fin n) : Fin n :=
  if (c : ℕ) < q then c else ⟨n - 1 - (c - q), by have := c.2; omega⟩
theorem flipFun_val {n : ℕ} (q : ℕ) (c : Fin n) :
    (flipFun q c : ℕ) = if (c : ℕ) < q then (c : ℕ) else n - 1 - (c - q) := by
  unfold flipFun
  split_ifs <;> rfl
theorem flipFun_invol {n : ℕ} (q : ℕ) : Function.Involutive (flipFun (n := n) q) := fun c => by
  apply Fin.ext
  have := c.2
  rw [flipFun_val, flipFun_val]
  split_ifs <;> omega
def flipPerm {n : ℕ} (q : ℕ) : Equiv.Perm (Fin n) := (flipFun_invol q).toPerm
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
end GlobalTheory.HolRead.AntiHol
end


