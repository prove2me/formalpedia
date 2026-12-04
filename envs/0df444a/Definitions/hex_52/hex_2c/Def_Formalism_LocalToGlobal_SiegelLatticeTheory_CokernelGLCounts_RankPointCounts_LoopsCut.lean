-- Prove2me | Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:12:11.730061+00:00
-- url     : https://prove2.me/theorems/522ccda0-3bfc-5b12-a290-dd00b21a8464
-- title:
--   Loops Cut
-- statement:
--   Definitions and structural lemmas for Loops Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
namespace Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
def bigS (s : ℕ) : Set (τ × τ) := {p | p ∈ X.allPairs X.nzSet ∧ X.s0 p.1 p.2 = s}
def rowS (C : ℝ) (k r f s : ℕ) (b g v Gam : ℝ) (Xi : ℕ → ℝ) : ℝ :=
  Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow C k (2 * r + 2) f s b g v Gam Xi +
    Gam ^ 2 * Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow C k (2 * r + 2) f s b g v Gam Xi
def oneT (C : ℝ) (k r f : ℕ) (b g Gam : ℝ) : ℝ :=
  C ^ f * Formalism.HermitianLatticeCounting.LatticeSumBounds.bigH C (2 * r + 2) f b ^ (C * ((2 * r + 2 : ℕ) : ℝ) ^ 3) * Gam *
    Real.exp (C * ((2 * r + 2 : ℕ) : ℝ) ^ 6 * f * Real.log b) *
    Real.sqrt ((C * g⁻¹ ^ (2 * r + 1) * ((k : ℝ) ^ r)⁻¹) ^ (k * f))
def ClassLe (Q : Set (τ × τ)) (B : ℝ) : Prop := X.Gam1 * RowsOther.ampSum X Q ≤ B
end Gen
section Sizes
variable (D : D7) (large₂ : SizeData₂ D)
def unitM : ℝ := (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L
def gamCap (C : ℝ) : ℝ := Real.exp (min large₂.CGam C * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L)
end Sizes
section Closed
def RowsSC : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ A₀ C₀ : ℝ, 1 ≤ A₀ ∧ 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ C'₀ Cl₀ : ℝ,
    ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp D large₂ u u' C' Cl Cg cb Cw cT CT C0 A → ConcTie X Y → (Y.tO u u').AbsConv →
      ∀ s, 2 ≤ s → s ≤ D.R.k →
        ClassLe (Y.tO u u') (bigS (Y.tO u u') s)
          (A₀ * rowS C D.R.k D.R.rS D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
            (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C) * ddC X Y u u')
def OneSC : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ A₀ C₀ : ℝ, 1 ≤ A₀ ∧ 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ C'₀ Cl₀ : ℝ,
    ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp D large₂ u u' C' Cl Cg cb Cw cT CT C0 A → ConcTie X Y → (Y.tO u u').AbsConv →
        ClassLe (Y.tO u u') ((Y.tO u u').nsc (Y.tO u u').genSet)
          (A₀ * oneT C D.R.k D.R.rS D.R.f large₂.sc.b (X.B.g : ℝ) (GamS D large₂) * ddC X Y u u')
def XiSizesC : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ C'₀ Cl₀ : ℝ,
    ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp D large₂ u u' C' Cl Cg cb Cw cT CT C0 A →
        Formalism.HermitianLatticeCounting.LatticeSumBounds.XiHyp C D.R.k (2 * D.R.rS + 2) D.R.f large₂.sc.b D.host.v (NT D u) (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C)
end Closed
end Formalism.L2.SG.LoopsCut
namespace Formalism.L2.SG.LoopsCut
end Formalism.L2.SG.LoopsCut


