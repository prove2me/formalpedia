-- Prove2me | Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:22:01.191765+00:00
-- url     : https://prove2.me/theorems/133cf5ea-427a-4c13-9b69-cafe9c41b120
-- title:
--   Stmt Loc FOf Counts All
-- statement:
--   Definitions and structural lemmas for Stmt Loc FOf Counts All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
def IsLab (k : Fin 2) (f : (ZMod (D.host.g k))[X]) : Prop :=
  f.Monic ∧ f.natDegree = D.R.r ∧ f.coeff 0 ≠ 0
def Eii (k : Fin 2) (f : (ZMod (D.host.g k))[X]) : Prop :=
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  IsLab D k f ∧ Squarefree f ∧ ¬ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ Formalism.CyclotomicNorms.BB D.R.r (D.host.g k) →
    ∀ x ∈ Formalism.CyclotomicNorms.rootsBar f, ∀ y ∈ Formalism.CyclotomicNorms.rootsBar f,
      Formalism.CyclotomicNorms.primeToPart ℓ x = Formalism.CyclotomicNorms.primeToPart ℓ y → x = y)
def Eiii (k : Fin 2) (c : (ZMod (D.host.g k))ˣ) (f : (ZMod (D.host.g k))[X]) : Prop :=
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  IsLab D k f ∧ Squarefree f ∧ ¬ (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ D.host.g k → ∀ x ∈ Formalism.CyclotomicNorms.rootsBar f,
    Formalism.CyclotomicNorms.primeToPart ℓ x ≠ Formalism.CyclotomicNorms.primeToPart ℓ
      (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) (c : ZMod (D.host.g k))))
def Eiv (k : Fin 2) (a : ℕ) (f : (ZMod (D.host.g k))[X]) : Prop :=
  IsLab D k f ∧ Squarefree f ∧ ∃ q : (ZMod (D.host.g k))[X], q ∣ f ∧ q.natDegree = a
def Ev (k : Fin 2) (f : (ZMod (D.host.g k))[X]) : Prop :=
  IsLab D k f ∧ Squarefree f ∧ ¬ ∃ q : (ZMod (D.host.g k))[X], Irreducible q ∧ q ∣ f ∧ q.natDegree.Prime ∧
    D.R.r < 2 * q.natDegree ∧ q.natDegree + 3 ≤ D.R.r
def Counts : Prop :=
  TieAdmG D → 100 ≤ D.R.r → ∀ k : Fin 2, 2 ^ 12 ≤ D.host.g k →
    (∀ T : Finset (ZMod (D.host.g k))[X], (∀ f ∈ T, Eii D k f) →
      (T.card : ℝ) ≤ 23 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ)) *
        (D.host.g k : ℝ) ^ D.R.r) ∧
    (∀ (c : (ZMod (D.host.g k))ˣ) (T : Finset (ZMod (D.host.g k))[X]), (∀ f ∈ T, Eiii D k c f) →
      (T.card : ℝ) ≤ (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) +
        (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) * (D.host.g k : ℝ) ^ D.R.r) ∧
    (∀ a : ℕ, 1 ≤ a → 2 * a ≤ D.R.r → ∀ T : Finset (ZMod (D.host.g k))[X], (∀ f ∈ T, Eiv D k a f) →
      (T.card : ℝ) ≤ 7 / 8 * (D.host.g k : ℝ) ^ D.R.r) ∧
    (∀ T : Finset (ZMod (D.host.g k))[X], (∀ f ∈ T, Ev D k f) →
      (T.card : ℝ) ≤ (1 - 1 / (5 * Real.log D.R.r)) * (D.host.g k : ℝ) ^ D.R.r)
variable {D}
end Formalism.MainNotions.N.LocalShareBounds


