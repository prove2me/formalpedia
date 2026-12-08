-- Prove2me | Definitions.hex_13.hex_ec.Def_Prove2MeSevenCoordinateCriticalPlane
-- name    : Prove2MeSevenCoordinateCriticalPlane
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:37:29.527043+00:00
-- url     : https://prove2.me/theorems/13ec1104-b3f0-5df8-a4dc-4c9348a17c53
-- title:
--   The unique critical rational plane in the seven-coordinate runner torus — definitions
-- statement:
--   The image of the rational plane modulo integer coordinates is parametrized by real linear combinations of the two integer generators. One closed period in each coefficient suffices for the torus maximum. The canonical real plane has six consecutive multiples of its first parameter and one independent last coordinate.
-- source:
--   Yi, Gill and Bu, Lonely Runner results, Lemma 11.2 and Theorem 11.1(iii); classification of the seven-coordinate critical planes, https://arxiv.org/html/2610.40694v1#S11

import Mathlib

namespace Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

noncomputable def loneliness (D : List ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf {y : ℝ | ∃ d ∈ D, y=phaseDistance ((d : ℝ)*t)}) ''
    Set.Icc (0 : ℝ) 1)

def Primitive (k : ℕ) (D : List ℕ) : Prop :=
  D.length=k ∧ D.Nodup ∧ (∀ d ∈ D, 0 < d) ∧ D.foldr Nat.gcd 0=1

def NearTight (k : ℕ) (D : List ℕ) : Prop :=
  loneliness D < 1/(k : ℝ)

def ContainsDilation (W D : List ℕ) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∀ w ∈ W, ∃ d ∈ D, (d : ℝ)=r*(w : ℝ)

def TwoParameterForm (D : List ℕ) : Prop :=
  ∃ s t : ℤ,
    D.Perm ([s,t,s+t,2*s+t,3*s+t,3*s+2*t].map Int.natAbs)

def cliqueFamily (k s : ℕ) : List ℕ :=
  (k*s) :: List.range' 1 (k-1)

def embedding (w z : Fin 7 → ℤ) (s t : ℝ) : Fin 7 → ℝ :=
  fun i => s*(w i : ℝ)+t*(z i : ℝ)

def plane (w z : Fin 7 → ℤ) : Set (Fin 7 → ℝ) :=
  {x | ∃ s t : ℝ, embedding w z s t=x}

def Independent (w z : Fin 7 → ℤ) : Prop :=
  ∀ s t : ℝ, embedding w z s t=0 → s=0 ∧ t=0

noncomputable def planeLoneliness (w z : Fin 7 → ℤ) : ℝ :=
  sSup {r | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    r=sInf (Set.range (fun i : Fin 7 => phaseDistance (embedding w z s t i)))}

def canonical (e : Equiv.Perm (Fin 7)) (sign : Fin 7 → Bool) : Set (Fin 7 → ℝ) :=
  {x | ∃ s t : ℝ, ∀ i : Fin 7,
    x (e i)=(if sign i then -1 else 1)*(if i.val<6 then ((i.val+1 : ℕ) : ℝ)*s else t)}

end Prove2MeSevenCoordinateCriticalPlane


