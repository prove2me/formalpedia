-- Prove2me | Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- name    : Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:00:00.705055+00:00
-- url     : https://prove2.me/theorems/9886dc56-81da-5d72-bca4-23cef71efed2
-- title:
--   Top Choice Bounds
-- statement:
--   Definitions and structural lemmas for Top Choice Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
def RestFrames (_D : D7) : Prop :=
  ∀ (n' : ℕ) [NeZero n'] (TT : Finset (Fin n')) (r L₁ L₂ u M₀ G' N₁ : ℕ),
    OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁ → Even n' → 2 ≤ r → OrbitFrames n' TT r L₁ L₂ u G' N₁
def logBoundConstant (r : ℕ) (h : ℝ) : ℝ := ((h + 3) / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) + 6) * (6 * (r : ℝ) + 1) * 2
section Frames
open Finset Classical Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']
end Frames
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
section Seg
variable {n' : ℕ}
end Seg
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.MainNotions.G Formalism.MainNotions
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Formalism.FrobeniusOrbits
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
section Scaled
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
end Scaled
section VGe
variable {p : ℕ} (G : GAtP p) {V : Type} [AddCommGroup V] [Module G.Kf V] [Module G.O V] [IsScalarTower G.O G.Kf V]
end VGe
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
section Marg
variable {α : Type*} [Fintype α] [DecidableEq α]
end Marg
variable {D : D7} {L : SizeData₂ D}
def TopsChoiceInequality (D : D7) (L : SizeData₂ D) (Cb : ℝ) : Prop :=
  ∀ n' : ℕ, n' ∣ D.R.n → L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) →
    (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x + 1) * ((6 * rG L.sc + 1) * goodU L.sc.delta1) ≤ n' ∧
    (n' : ℝ) * ((L2 D L.sc).choose (KG L.sc) : ℝ) * L.sc.delta1 ^ (KG L.sc) +
      (n' : ℝ) * (1 - Formalism.G0.markedBound L.sc.delta1 (rG L.sc) (goodU L.sc.delta1)) ^
        (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) +
      (n' : ℝ) * Formalism.G0.binUpper (Gp L.sc) L.sc.delta1 (N1 L.sc - 1) ≤ Cb * L.sc.x ^ (-2 : ℝ)
section Sharp
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
end Sharp
def SharpTopsChoiceInequality (D : D7) (L : SizeData₂ D) (Cb : ℝ) : Prop :=
  ∀ n' : ℕ, n' ∣ D.R.n → L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) →
    (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x + 1) * ((6 * rG L.sc + 1) * goodU L.sc.delta1) ≤ n' ∧
    (L2 D L.sc : ℝ) * ((L2 D L.sc).choose (KG L.sc) : ℝ) * L.sc.delta1 ^ (KG L.sc) +
      (n' : ℝ) * ((L2 D L.sc).choose (KG L.sc + 1) : ℝ) * L.sc.delta1 ^ (KG L.sc + 1) +
      (n' : ℝ) * (1 - Formalism.G0.markedBound L.sc.delta1 (rG L.sc) (goodU L.sc.delta1)) ^
        (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) +
      (n' : ℝ) * Formalism.G0.binUpper (Gp L.sc) L.sc.delta1 (N1 L.sc - 1) ≤ Cb * L.sc.x ^ (-2 : ℝ)
section Num
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
end Num
section Assemble
open Formalism.G0
end Assemble
section Fam
end Fam
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
structure bt_H (D : D7) (L : SizeData₂ D) (K : Consts) (Ce S : ℝ) : Prop where
  forty_le_bound : 40 ≤ S
  cl0 : 0 < Ce * Real.log L.sc.x
  cl : Ce * Real.log L.sc.x ≤ S
  de : 1 / L.sc.delta1 ≤ S
  k : (D.R.k : ℝ) ≤ S
  n : (D.R.n : ℝ) ≤ S
  r : (rG L.sc : ℝ) ≤ S
  la : 2 * Real.log L.sc.a ≤ S
  c : cG L ≤ S
  xA : L.sc.x ^ Scale.A ≤ S
  Q : L.sc.X' ^ (Gp L.sc) ≤ S
  KDI : K.DI ≤ S
  integral_constant_le_bound : K.kappaThresholdTwo ≤ S
  b' : S ^ 20 ≤ L.sc.b'
  La : (N1 L.sc : ℝ) * La K L.sc ≤ D.R.k
  firstLength_le_prime_bound : (N1 L.sc : ℝ) ≤ L.sc.p0 D.R.k
  pX : 120 * (Ce * Real.log L.sc.x) * L.sc.p0 D.R.k ≤ L.sc.X'
  N1 : (N1 L.sc : ℝ) ≤ Ce * Real.log L.sc.x
  bot : ∀ t, (L.bT t : ℝ) ≤ 2 * L.sc.b'
  cnt : ∀ (n' : ℕ) (TT : Finset (Fin n')), L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) →
    IsGoodOrbit n' TT (L2 D L.sc) (KG L.sc) (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x →
    (n' : ℝ) * L.sc.delta1 / (Ce * Real.log L.sc.x) ≤ TT.card ∧ (TT.card : ℝ) ≤ 40 * n' * L.sc.delta1
structure bt_O (L : SizeData₂ D) (X : Inst D L) (S : ℝ) (p : ℕ) (t0 : HH D) : Prop where
  hp : p.Prime
  hcl : IsResidueClassZero D p
  hrep : t0 ∈ reps X p
  SB : S ^ 20 ≤ L.sc.a / p
  bB : L.sc.b' ≤ L.sc.a / p
  nS : (addOrderOf (hP D p) : ℝ) ≤ S
  N1 : (1 : ℝ) ≤ (Nv X p t0 : ℝ)
  NS : (Nv X p t0 : ℝ) ≤ S ^ 2
  nN : (addOrderOf (hP D p) : ℝ) ≤ S * S * (Nv X p t0 : ℝ)
  Np : NplusF L.sc (addOrderOf (hP D p)) ≤ 40 * S * (Nv X p t0 : ℝ)
  NpS : NplusF L.sc (addOrderOf (hP D p)) ≤ 40 * S
  lb0 : 0 ≤ Real.logb p L.sc.a
  lb : Real.logb p L.sc.a ≤ S
  Q : Qp L.sc p ≤ S
def bt_C (K : Consts) (r Ce9 : ℝ) : ℝ :=
  6 * K.tII * r + 5 * r + K.DII + 2 * K.kappaThresholdOne + K.kappaThresholdTwo + K.DI + 6 + Ce9
def RestTauSz {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ Ce x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ S : ℝ, bt_H (Fm.D x i) (Fm.L x i) Fm.GK Ce S
section Places
open NumberField IsDedekindDomain
end Places
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
section Large
variable {D : D7} {L : SizeData₂ D}
end Large
end Formalism.MainNotions.G.TopChoiceBounds
end
noncomputable section
namespace Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
end Formalism.MainNotions.G.TopChoiceBounds
end


