-- Prove2me | Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:53:52.562428+00:00
-- url     : https://prove2.me/theorems/8ca14f12-d268-4a50-a17d-a7d94970e2a8
-- title:
--   Coarse
-- statement:
--   Definitions and structural lemmas for Coarse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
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
namespace Dat
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
open Classical in

def toLate (j : ℤ) : Finset ℤ := (X.F.letters j).filter fun x => ¬ X.F.IsW j x
open Classical in

def row (j x : ℤ) (i : Fin r) : ℤ :=
  let l := ((X.F.letters j).filter fun z => Even z ∧ z < x).sort (· ≤ ·)
  l.getD (l.length - r + i.val) 0
def detPl (O : Type) [CommRing O] (j x : ℤ) : MvPolynomial (ℤ × Fin r) O :=
  Matrix.det (Matrix.of fun a b : Fin r => (MvPolynomial.X (X.row j x a, b) : MvPolynomial (ℤ × Fin r) O))
def DlSeg (O : Type) [CommRing O] (j : ℤ) : MvPolynomial (ℤ × Fin r) O :=
  ∏ x ∈ X.toLate j, X.detPl O j x ^ X.sg p K j x
def Dl (O : Type) [CommRing O] : RRing O n' (r + K) :=
  ∏ j ∈ Finset.range X.F.J, phSeg O K p X.F (j : ℤ) (plEmb O r K (X.DlSeg p K O j))
def Et (t : Fin n') : ℕ :=
  ∑ j ∈ Finset.range X.F.J, ∑ x ∈ X.toLate j, X.sg p K j x *
    ∑ i : Fin r, if posOf n' (X.row j x i) = t then p ^ X.F.dist j (X.row j x i) else 0
def a' (t : Fin n') : ℕ := X.d t - X.Et p K t
def Rj (j : ℤ) : ℕ :=
  Nat.log p ⌊X.a / (8 * X.Y * k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ X.F.dist j (X.F.fr (j - 1) 0))⌋₊
def Qc (j : ℤ) : ℕ :=
  p ^ (X.F.fr (j + 1) (r - 1) - X.F.fr j (r - 1) + (X.Rj p K (j + 1) : ℤ) - (X.Rj p K j : ℤ)).toNat
def m0 : ℕ := (r + K) * X.Ns + 1
def phc (O : Type) [CommRing O] (j : ℤ) : SegRing O r K →ₐ[O] RRing O n' (r + K) :=
  aeval fun v => MvPolynomial.X (posOf n' v.1, v.2) ^ (p ^ (X.F.dist j v.1 + X.Rj p K j))
def IsCLabel (l : Fin n' × Fin (r + K) →₀ ℕ) : Prop :=
  ∀ j : ℤ, ∀ x ∈ X.F.letters j, ¬ X.F.IsW j x → ∀ c, l (posOf n' x, c) < p ^ (X.F.dist j x + X.Rj p K j)
def resSet (j : ℤ) : Set (ℤ × Fin (r + K) →₀ ℕ) :=
  {m | ∀ i < r, ∀ c : Fin r, m (X.F.fr j i, Fin.castAdd K c) < X.Qc p K j}
def segDegSet (b : ℤ → ℕ) : Set (ℤ × Fin (r + K) →₀ ℕ) := {m | ∀ x, ∑ c : Fin (r + K), m (x, c) = b x}
def Bw (j y : ℤ) : ℤ :=
  ((X.a' p K (posOf n' y) / p ^ (X.F.dist j y + X.Rj p K j) : ℕ) : ℤ) - ((r + K + r + 1 : ℕ) : ℤ)
open Classical in

def thc (j : ℤ) (b : ℤ → ℕ) (x : ℤ) : ℝ :=
  (2 / 3) * (if X.F.IsW j (X.F.oldest j x) then ((X.Bw p K j (X.F.oldest j x) - (X.m0 K : ℤ) : ℤ) : ℝ)
    else (b (X.F.oldest j x) : ℝ))
def oc (j x : ℤ) : ℝ :=
  X.La * X.a / ((p : ℝ) * k (r := r) K * (p : ℝ) ^ (X.F.dist j x + X.Rj p K j)) +
    (if Even x then 4 * X.a * (p : ℝ) ^ (-((X.F.dist j (X.F.oldest j x) : ℤ) + (X.Rj p K j : ℤ))) else 0)
variable [NeZero r] [NeZero K]
def Mj (O : Type) [CommRing O] (j : ℤ) (b : ℤ → ℕ) : Submodule O (SegRing O r K) :=
  XX' O r K X.F j (fun _ => (X.m0 K : ℤ)) (X.thc p K j b) (X.oc p K j) ⊓
    restrictSupport O (segDegSet (r := r) K b) ⊓ restrictSupport O (X.resSet p K j)
def lamGen (O : Type) [CommRing O] : Set (RRing O n' (r + K)) :=
  {u | ∃ (b : ℤ → ℤ → ℕ) (y : ℤ → SegRing O r K) (l : Fin n' × Fin (r + K) →₀ ℕ),
      (∀ j, y j ∈ X.Mj p K O j (b j)) ∧ X.IsCLabel p K l ∧
      u = (∏ j ∈ Finset.range X.F.J, X.phc p K O (j : ℤ) (y j)) * monomial l 1 ∧
      u ∈ RRdeg O n' (r + K) (X.a' p K)}
def LamBar (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Submodule (FF O) (RRing (FF O) n' (r + K)) :=
  Submodule.span (FF O) (MvPolynomial.map (IsLocalRing.residue O) '' X.lamGen p K O)
end Dat
def DiscriminantNonzeroModUniformiser : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], X.Hyp p K →
    MvPolynomial.map (IsLocalRing.residue O) (X.Dl p K O) ≠ 0
def GeneratorModuloUniformiser (C₀ : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], UniformizedDVR p O → X.Hyp p K → C₀ ≤ X.CLa → C₀ ≤ X.Ck →
    ∀ u ∈ X.lamGen p K O, ∃ g ∈ X.gen p K O,
      MvPolynomial.map (IsLocalRing.residue O) (X.Dl p K O * u) = MvPolynomial.map (IsLocalRing.residue O) g
def RestCount (C₀ Crk : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O], UniformizedDVR p O → X.Hyp p K → C₀ ≤ X.CLa → C₀ ≤ X.Ck →
    ((p : ℝ) ^ n') ^ (-((r * K : ℕ) : ℤ)) * X.bound K Crk ≤ (Module.finrank (FF O) (X.LamBar p K O) : ℝ)
end Formalism.MainNotions.SelectionLemmas.Pf


