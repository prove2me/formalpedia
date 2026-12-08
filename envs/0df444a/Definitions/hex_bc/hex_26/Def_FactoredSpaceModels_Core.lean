-- Prove2me | Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core
-- name    : FactoredSpaceModels_Core
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:44:53.175699+00:00
-- url     : https://prove2.me/theorems/bc2604fa-a049-5ee3-99ca-e1cb8c0f4228
-- title:
--   Factored spaces, history, and structural independence
-- statement:
--   Let $\Omega=\prod_{i\in I}\Omega_i$ be a factored space with coordinate variables $U_i(\omega)=\omega_i$. For an event $C\subseteq\Omega$, write $C_J$ for its projection onto the coordinates in $J\subseteq I$. We say that $J$ **disintegrates** $C$ if $C=C_J\times C_{I\setminus J}$. It **generates** $X$ given $C$ if it disintegrates $C$ and the coordinates $U_J$ determine $X$ on $C$. The **history** is
--   $$
--   \mathcal H(X\mid C)=\bigcap\{J\subseteq I : J\text{ generates }X\text{ given }C\}.
--   $$
--   The variables $X$ and $Y$ are **structurally independent given** $Z$ if $\mathcal H(X\mid Z=z)\cap\mathcal H(Y\mid Z=z)=\varnothing$ for every value $z$.
-- source:
--   https://arxiv.org/html/2412.02579v2 (Definitions 4.2, 4.5–4.6 and 4.10)

import Mathlib.Data.Fintype.Powerset

namespace FactoredSpaceModels

open Classical Finset

universe u v

structure FactoredSpace (I : Type u) where
  Factor : I → Type v

variable {I : Type*} in
instance FactoredSpace.instCoeSort : CoeSort (FactoredSpace I) (Type _) :=
  ⟨fun Ω => (i : I) → Ω.Factor i⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpace I}

/-- Projection of an indexed outcome to a coordinate set. -/
def projectCoords (J : Finset I) (ω : Ω) : ((j : ↥J) → Ω.Factor j) :=
  fun j => ω j

/-- Projection of an event, as in the paper's operations on indexed families. -/
def projectEvent (J : Finset I) (C : Set Ω) : Set (((j : ↥J) → Ω.Factor j)) :=
  projectCoords J '' C

def merge (J : Finset I) (ω₁ ω₂ : Ω) : Ω :=
  fun i => if i ∈ J then ω₁ i else ω₂ i

def Disintegrates (J : Finset I) (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → merge J ω₁ ω₂ ∈ C

def OnlyDependsOn {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (∀ i ∈ J, ω₁ i = ω₂ i) → X ω₁ = X ω₂

def Generates {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  Disintegrates J C ∧ OnlyDependsOn J X C

noncomputable def ℋ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Finset I :=
  (⋂ (J : Finset I) (_ : Generates J X C), (J : Set I)).toFinset

noncomputable def ℋₑ (A C : Set Ω) : Finset I :=
  ℋ (fun ω => (decide (ω ∈ A) : Bool)) C

def StructIndep {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : Prop :=
  ∀ z : γ, (ℋ X {ω | Z ω = z}) ∩ (ℋ Y {ω | Z ω = z}) = ∅

end FactoredSpaceModels


