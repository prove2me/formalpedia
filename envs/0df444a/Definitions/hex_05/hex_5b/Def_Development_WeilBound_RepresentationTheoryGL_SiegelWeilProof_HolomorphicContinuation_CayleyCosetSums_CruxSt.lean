-- Prove2me | Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:03.471032+00:00
-- url     : https://prove2.me/theorems/055b98f8-b09f-5b29-9e2f-77d130ae30e1
-- title:
--   Crux St
-- statement:
--   Definitions and structural lemmas for Crux St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CruxSt.lean

import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_aa.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ScalarSectionCompactBlockInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
namespace PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def DomZ (n : ℕ) : Set (M2 n) := {x | x ∈ Dom n ∧ (u1 x).det * (ub1 x).det ∈ Complex.slitPlane}
def KappaC : Prop :=
  ∀ (N : ℕ) (t : ℂ), detD (fun T : Matrix (Fin N) (Fin N) ℂ => (1 + T).det ^ t) = ∏ i ∈ Finset.range N, (t + i)
def CayleyC : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℂ),
    detD (fun T : Matrix ι ι ℂ => (1 + A * T).det ^ t) = (∏ i ∈ Finset.range (Fintype.card ι), (t + i)) * A.det
def DjZ : Prop :=
  ∀ (n m : ℕ) (e : ℤ) (j : ℕ) (z : ℂ) (x : M2 n), j ≤ n → x ∈ DomZ n →
    detD (fun T : Matrix (blkA (n := n) j) (blkA j) ℂ => detD (fun S : Matrix (blkB (n := n) j) (blkB j) ℂ =>
      fz m e z (x * mX 1 (embOn (blkA j) T) (embOn (blkB j) S) 1))) =
    (∏ i ∈ Finset.range j, ((i : ℂ) - z)) * (∏ i ∈ Finset.range (n - j), ((i : ℂ) - m - z)) *
      fz m e z x * minorOn (blkA j) (wM x) * minorOn (blkB j) (wM x)⁻¹
def FzHol : Prop :=
  ∀ (n m : ℕ) (e : ℤ), IsOpen (DomZ n) ∧ GSet n ⊆ DomZ n ∧
    AnalyticOnNhd ℂ (fun p : ℂ × M2 n => fz m e p.1 p.2) (Set.univ ×ˢ DomZ n)
end PositivityTheory.Rg.Sw.HSt


