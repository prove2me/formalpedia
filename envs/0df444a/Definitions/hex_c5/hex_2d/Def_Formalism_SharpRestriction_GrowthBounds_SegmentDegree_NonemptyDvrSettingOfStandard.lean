-- Prove2me | Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:15:24.732464+00:00
-- url     : https://prove2.me/theorems/c52d92ba-f0cd-4fe6-91bc-98c779d302e8
-- title:
--   Nonempty Dvr Setting Of Standard
-- statement:
--   Definitions and structural lemmas for Nonempty Dvr Setting Of Standard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NonemptyDvrSettingOfStandard.lean

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
structure Dat (n' r : ℕ) where
  F : Frames n' r
  deg : Fin n' → ℕ
  L₁ : ℕ
  N₁ : ℕ
  Ns : ℕ
  E₀ : ℕ
  mStar : ℕ
  E' : Fin n' → ℕ
  a : ℝ
  Y : ℝ
  Q : ℝ
  CLa : ℝ
  Ck : ℝ
namespace Dat
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
structure Hyp : Prop where
  prime : p.Prime
  even : Even n'
  p13 : 13 ≤ p
  r2 : 2 ≤ r
  valid : X.F.Valid X.L₁ X.N₁
  degs : ∀ t ∈ X.F.TT, X.a ≤ (X.deg t : ℝ) ∧ (X.deg t : ℝ) ≤ 2 * X.a
  card : ∀ j : ℤ, (X.F.letters j).card ≤ X.Ns
  NsN₁ : X.Ns ≤ X.N₁
  NsN : X.Ns ≤ 2 * X.F.TT.card
  NsK : X.Ns + r ≤ K
  twist : ∀ j : ℤ, ∀ x ∈ X.F.letters j, (p : ℝ) ^ X.F.dist j x ≤ X.Q
  Y1 : 1 ≤ X.Y
  P1 : X.Ck * (X.Ns : ℝ) ^ 2 * Real.log X.a ≤ ((r + K : ℕ) : ℝ)
  P2 : 128 * ((r + K : ℕ) : ℝ) ^ 2 * (X.Ns : ℝ) * X.Y ^ 2 ≤ (p : ℝ) ^ ((X.L₁ : ℤ) - 1)
  E'le : ∀ t ∈ X.F.TT, X.E' t ≤ X.E₀
  P3 : 32 * (p : ℝ) * X.Y * ((r + K : ℕ) : ℝ) ^ 2 * (X.Ns : ℝ) * X.Q ^ 2 * ((X.E₀ : ℝ) + X.mStar + 1) ≤ X.a
def k : ℝ := ((r + K : ℕ) : ℝ)
def La : ℝ := X.CLa * (X.Ns : ℝ) ^ 2 * Real.log X.a
def Bo (j x : ℤ) : ℝ :=
  (X.deg (posOf n' (X.F.oldest j x)) : ℝ) / (p : ℝ) ^ X.F.dist j (X.F.oldest j x)
def sg (j x : ℤ) : ℕ := ⌊X.Bo p j x / (k (r := r) K ^ 2 * X.Y)⌋₊
def mg (j x : ℤ) : ℤ := (X.mStar : ℤ) + (X.sg p K j x : ℤ)
def th (j x : ℤ) : ℝ := X.Bo p j x / 2
def o (j x : ℤ) : ℝ :=
  X.La * X.a / ((p : ℝ) * k (r := r) K * (p : ℝ) ^ X.F.dist j x) +
    (if Even x then (10 : ℝ) else 1) * X.a * (p : ℝ) ^ (-((X.L₁ : ℤ) + (X.F.dist j x : ℤ)))
def d : Fin n' → ℕ := fun t => if t ∈ X.F.TT then X.deg t - X.E' t else 0
variable [NeZero r] [NeZero K]
def XXs (O : Type) [CommRing O] (j : ℤ) : Submodule O (SegRing O r K) :=
  XX' O r K X.F j (X.mg p K j) (X.th p j) (X.o p K j)
def gen (O : Type) [CommRing O] : Set (RRing O n' (r + K)) := Gen O p K X.F (X.XXs p K O) X.d
def NN (O : Type) [CommRing O] : Submodule O (RRing O n' (r + K)) := Submodule.span O (X.gen p K O)
omit [NeZero n'] [NeZero r] [NeZero K] in

def bound (Crk : ℝ) : ℝ := (1 - Crk * (X.F.TT.card : ℝ) * (r : ℝ) ^ 2 * k (r := r) K / X.Y) *
    ∏ t ∈ X.F.TT, ((Nat.choose (X.deg t + (r + K) - 1) (r + K - 1) : ℕ) : ℝ)
def NNbar (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Submodule (FF O) (RRing (FF O) n' (r + K)) :=
  Submodule.span (FF O) (MvPolynomial.map (IsLocalRing.residue O) '' X.gen p K O)
end Dat
def RestDeg : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O],
    X.Hyp p K → 0 ≤ X.CLa →
    ∀ P ∈ X.NN p K O, ∀ mm ∈ P.support,
      (vsDeg mm : ℝ) ≤ 10 * (X.F.TT.card : ℝ) *
        (X.La * X.a / ((p : ℝ) * Dat.k (r := r) K) + X.a * (p : ℝ) ^ (-(X.L₁ : ℤ)) + Dat.k (r := r) K * X.Q)
def RestSel : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (σ : Type) (s : Set (σ →₀ ℕ)), s.Finite →
    ∀ G : Set (MvPolynomial σ O), (∀ g ∈ G, g ∈ restrictSupport O s) →
    ∃ Sg : Submodule O (MvPolynomial σ O), Sg ≤ Submodule.span O G ∧
      (∃ T : Submodule O (MvPolynomial σ O), IsCompl Sg T) ∧
      (∃ (ιb : Type) (b : Module.Basis ιb O Sg), ∀ i, (b i : MvPolynomial σ O) ∈ G) ∧
      Module.finrank O Sg =
        Module.finrank (FF O) (Submodule.span (FF O) (MvPolynomial.map (IsLocalRing.residue O) '' G))
def RestRank (C₀ Crk : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], UniformizedDVR p O → X.Hyp p K → C₀ ≤ X.CLa → C₀ ≤ X.Ck →
    ((p : ℝ) ^ n') ^ (-((r * K : ℕ) : ℤ)) * X.bound K Crk ≤ (Module.finrank (FF O) (X.NNbar p K O) : ℝ)
end Formalism.MainNotions.SelectionLemmas.Pf


