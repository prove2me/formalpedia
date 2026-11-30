-- Prove2me | Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:57:39.44321+00:00
-- url     : https://prove2.me/theorems/c359603e-9419-4e4d-9ee1-9c35922f4289
-- title:
--   Discriminant Ne Zero Of Residue Ne Zero
-- statement:
--   Definitions and structural lemmas for Discriminant Ne Zero Of Residue Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNeZeroOfResidueNeZero.lean

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Dat
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
def zSeg (O : Type) [CommRing O] (j : ℤ) (y : SegRing O r K) (e : ℤ × Fin (r + K) →₀ ℕ) : SegRing O r K :=
  plEmb O r K (X.DlSeg p K O j) * expand (p ^ X.Rj p K j) y * monomial e 1
def IsEll (j : ℤ) (e : ℤ × Fin (r + K) →₀ ℕ) : Prop :=
  (∀ v, e v ≠ 0 → v.1 ∈ X.toLate j) ∧ ∀ v, e v < p ^ X.Rj p K j
def Step2 (j : ℤ) (b : ℤ → ℕ) : Prop :=
  ∀ z ∈ X.F.LLset j,
    (X.a' p K (posOf n' z) : ℝ) / (p : ℝ) ^ (X.F.dist j z + X.Rj p K j) - k (r := r) K < (b z : ℝ)
end Dat
def CoarseLabelFactorisation : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O],
    X.Hyp p K → ∀ l, X.IsCLabel p K l →
    ∃ (l0 : Fin n' × Fin (r + K) →₀ ℕ) (e : ℤ → (ℤ × Fin (r + K) →₀ ℕ)), IsLabel p X.F l0 ∧
      (∀ j, X.IsEll p K j (e j)) ∧
      (monomial l 1 : RRing O n' (r + K)) =
        monomial l0 1 * ∏ j ∈ Finset.range X.F.J, phSeg O K p X.F (j : ℤ) (monomial (e j) 1)
def TopDegreeComparison : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O],
    X.Hyp p K → ∀ (b : ℤ → ℤ → ℕ) (y : ℤ → SegRing O r K) (l : Fin n' × Fin (r + K) →₀ ℕ),
      (∀ j, y j ∈ X.Mj p K O j (b j)) → X.IsCLabel p K l →
      (∏ j ∈ Finset.range X.F.J, X.phc p K O (j : ℤ) (y j)) * monomial l 1 ∈ RRdeg O n' (r + K) (X.a' p K) →
      (∏ j ∈ Finset.range X.F.J, X.phc p K O (j : ℤ) (y j)) * monomial l 1 ≠ 0 →
      ∀ j ∈ Finset.range X.F.J, X.Step2 p K (j : ℤ) (b j)
def DiscriminantMultihomogeneous : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O],
    X.Dl p K O ∈ RRdeg O n' (r + K) (X.Et p K)
def DiscriminantNeZero : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], X.Hyp p K → X.Dl p K O ≠ 0
def TopCountLowerBounds (C₀ : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r),
    X.Hyp p K → C₀ ≤ X.CLa → C₀ ≤ X.Ck →
    (∀ t ∈ X.F.TT, (9 / 10 : ℝ) * (X.deg t : ℝ) ≤ (X.a' p K t : ℝ)) ∧ ∀ t, X.Et p K t ≤ X.d t
def SegmentReductionLiftsMultihomogeneous (C₀ : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], UniformizedDVR p O → X.Hyp p K → C₀ ≤ X.CLa → C₀ ≤ X.Ck →
    ∀ (j : ℤ) (b : ℤ → ℕ) (y : SegRing O r K) (e : ℤ × Fin (r + K) →₀ ℕ),
      y ∈ X.Mj p K O j b → X.IsEll p K j e → X.Step2 p K j b →
      ∀ β : ℤ → ℕ, X.zSeg p K O j y e ∈ Pol O (r + K) β →
      ∃ x ∈ X.XXs p K O j, x ∈ Pol O (r + K) β ∧
        MvPolynomial.map (IsLocalRing.residue O) x = MvPolynomial.map (IsLocalRing.residue O) (X.zSeg p K O j y e)
def SegmentImageMultihomogeneous : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O]
    (j : ℤ) (b : ℤ → ℕ) (y : SegRing O r K) (e : ℤ × Fin (r + K) →₀ ℕ),
    y ∈ Pol O (r + K) b → ∃ β : ℤ → ℕ, X.zSeg p K O j y e ∈ Pol O (r + K) β
def SegmentProductDegreeDetermined : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] (F : Frames n' r) (O : Type) [CommRing O]
    (x z : ℤ → SegRing O r K) (β : ℤ → ℤ → ℕ) (l0 : Fin n' × Fin (r + K) →₀ ℕ) (d : Fin n' → ℕ),
    (∀ j, x j ∈ Pol O (r + K) (β j)) → (∀ j, z j ∈ Pol O (r + K) (β j)) →
    (∏ j ∈ Finset.range F.J, phSeg O K p F (j : ℤ) (z j)) * monomial l0 1 ∈ RRdeg O n' (r + K) d →
    (∏ j ∈ Finset.range F.J, phSeg O K p F (j : ℤ) (z j)) * monomial l0 1 ≠ 0 →
    (∏ j ∈ Finset.range F.J, phSeg O K p F (j : ℤ) (x j)) * monomial l0 1 ∈ RRdeg O n' (r + K) d
end Formalism.MainNotions.SelectionLemmas.Pf


