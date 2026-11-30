-- Prove2me | Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:21:24.600478+00:00
-- url     : https://prove2.me/theorems/3a428aeb-386a-44d3-93e7-02ce54016189
-- title:
--   Genus Mass Pos Of Mass Lower Bound
-- statement:
--   Definitions and structural lemmas for Genus Mass Pos Of Mass Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Count
end Count
section Lat
variable (D : D7)
def SublatticeFGProjectiveRankLe (u : D.what₂.Word) : Prop :=
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ M : LatticeW D, M ≤ L0X D Λ (lf D F0) →
    Module.Finite (𝓞 D.host.E) M ∧ Module.Projective (𝓞 D.host.E) M ∧ finrank (𝓞 D.host.E) M ≤ D.R.k
def sublatticesAtLevel (M : LatticeW D) (j : ℕ) : Set (LatticeW D) := {M' | M' ≤ M ∧ sublatticeIndex' D M M' = j}
def levelWeight (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((j : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f))
def latticeQuadruples (L0 : LatticeW D) (s : ℕ) (n : Fin 4 → ℕ) : Set (LatticeW D × LatticeW D × LatticeW D × LatticeW D) :=
  {q | q.1 ∈ PrimSubs (D.sp.X 0).hT L0 (D.R.k - s) (n 0) ∧
    q.2 ∈ {t : LatticeW D × LatticeW D × LatticeW D | t.1 ∈ sublatticesAtLevel D q.1 (n 1) ∧
      t.2 ∈ {w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D t.1 (n 2) ∧ w.2 ∈ sublatticesAtLevel D t.1 (n 3)}}}
def indexBox (De : ℝ) : Set (Fin 4 → ℕ) := {q : Fin 4 → ℕ | (∀ i, 1 ≤ q i) ∧ ((∏ i, q i : ℕ) : ℝ) ≤ De}
end Lat
section Num
end Num
section Main
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
end Main
section Inv
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
end Inv
section Mean
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
def GenusMassPositive (C' Cl Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ what₂ : Finset (LatV D), IsRowReps D F0 what₂ → ∀ Λ : LatV D, IsRowLat D F0 Λ →
    0 < Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ (lf D F0))
end Mean
end Formalism.MainNotions.BridgeLemma₂
end


