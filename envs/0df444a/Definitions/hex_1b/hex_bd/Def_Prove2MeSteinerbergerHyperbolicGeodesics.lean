-- Prove2me | Definitions.hex_1b.hex_bd.Def_Prove2MeSteinerbergerHyperbolicGeodesics
-- name    : Prove2MeSteinerbergerHyperbolicGeodesics
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:28:50.079239+00:00
-- url     : https://prove2.me/theorems/1bbd4e0d-598a-588c-9401-10522665bbaf
-- title:
--   Nonattainment of the maximal closed-geodesic average on every closed hyperbolic surface — definitions
-- statement:
--   Use the real upper half-plane with the curvature-minus-one Poincaré metric and its Möbius actions of determinant one. The action is free, proper on compact sets and cocompact, giving the oriented closed hyperbolic quotient. A measurable fundamental region counts each orbit once and uses the hyperbolic area density. A lifted unit-speed geodesic is an isometric line with a positive deck-translation period. Simplicity means its points before one period are distinct modulo the action. The function is on base points and its normalized geodesic mean uses arc length.
-- source:
--   Steinerberger, Question 1.3, closed orientable hyperbolic surfaces, https://doi.org/10.1017/S0004972718001636

import Mathlib

namespace Prove2MeSteinerbergerHyperbolicGeodesics

open MeasureTheory

abbrev Plane := ℝ × ℝ
abbrev Half := {p : Plane | 0 < p.2}

def Upper : Set Plane := {p | 0 < p.2}

def Orbit {Γ : Type*} [Group Γ] [MulAction Γ Half] (p q : Half) : Prop :=
  ∃ g : Γ, g • p=q

def Mobius {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) : Prop :=
  ∃ a b c d : ℝ, a*d-b*c=1 ∧ ∀ p : Half,
    let x := p.val.1
    let y := p.val.2
    let den := (c*x+d)^2+(c*y)^2
    ((g • p).val.1=((a*x+b)*(c*x+d)+a*c*y^2)/den) ∧
    ((g • p).val.2=y/den)

def CompactHyperbolicAction (Γ : Type*) [Group Γ] [MulAction Γ Half] : Prop :=
  (∀ g : Γ, Mobius g) ∧
  (∀ g : Γ, ∀ p : Half, g • p=p → g=1) ∧
  (∀ K : Set Half, IsCompact K → {g : Γ | ∃ p ∈ K, g • p ∈ K}.Finite) ∧
  ∃ K : Set Half, IsCompact K ∧ ∀ p : Half, ∃ g : Γ, g • p ∈ K

noncomputable def areaDensity (p : Plane) : ℝ := 1/p.2^2

def FundamentalRegion (Γ : Type*) [Group Γ] [MulAction Γ Half] (D : Set Plane) : Prop :=
  MeasurableSet D ∧ D ⊆ Upper ∧
  (∀ p : Half, ∃! q : Half, q.val ∈ D ∧ Orbit (Γ := Γ) p q) ∧
  Integrable areaDensity ((volume : Measure Plane).restrict D) ∧
  0 < ∫ p in D, areaDensity p

def SmoothMeanZero (Γ : Type*) [Group Γ] [MulAction Γ Half] (D : Set Plane)
    (f : Plane → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k f Upper) ∧ (∀ g : Γ, ∀ p : Half, f (g • p).val=f p.val) ∧
  Integrable (fun p => f p*areaDensity p) ((volume : Measure Plane).restrict D) ∧
  (∫ p in D, f p*areaDensity p)=0

noncomputable def distance (p q : Half) : ℝ :=
  let u := 1+((p.val.1-q.val.1)^2+(p.val.2-q.val.2)^2)/(2*p.val.2*q.val.2)
  Real.log (u+Real.sqrt (u^2-1))

def Closed (Γ : Type*) [Group Γ] [MulAction Γ Half] (c : ℝ → Half) (T : ℝ) : Prop :=
  0 < T ∧ (∀ s t : ℝ, distance (c s) (c t)=|s-t|) ∧
  ∃ g : Γ, ∀ t : ℝ, g • c t=c (t+T)

def SimpleClosed (Γ : Type*) [Group Γ] [MulAction Γ Half] (c : ℝ → Half) (T : ℝ) : Prop :=
  Closed Γ c T ∧ ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T,
    Orbit (Γ := Γ) (c s) (c t) → s=t

noncomputable def mean (f : Plane → ℝ) (c : ℝ → Half) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, f (c t).val)/T

end Prove2MeSteinerbergerHyperbolicGeodesics


