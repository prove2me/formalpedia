-- Prove2me | Definitions.hex_e1.hex_f0.Def_ParticleGR_Framework
-- name    : ParticleGR_Framework
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T17:14:55.41+00:00
-- url     : https://prove2.me/theorems/e1f014e9-bd5c-5e98-9289-6723e91bddea
-- title:
--   Coordinate framework: metric, Christoffel, G tensor, covariant derivative
-- statement:
--   A coordinate calculus framework on R^4 for the note's tensor calculations: a symmetric metric field with inverse, partial derivatives via fderiv, Christoffel symbols (lower and upper), the note's G tensor (antisymmetrized first two Christoffel indices), and the covariant derivative of a covector. Campaign-seed setting for the provable identities of the Relativity and Particle Mechanics note.
-- source:
--   https://assumptionsofphysics.org/problems/004-ParticleGR ; https://github.com/assumptionsofphysics/assumptionsofphysics/blob/master/Notes/2018-ParticleGR/ParticleGravitation.tex

import Mathlib

namespace ParticleGR

open Matrix BigOperators

/-- Spacetime coordinates R^4. -/
abbrev ST := Fin 4 → ℝ

/-- A metric: a symmetric nondegenerate matrix field with a chosen inverse. -/
structure Metric where
  g : ST → Matrix (Fin 4) (Fin 4) ℝ
  ginv : ST → Matrix (Fin 4) (Fin 4) ℝ
  symm : ∀ x, (g x).IsSymm
  inv : ∀ x, g x * ginv x = 1

/-- Partial derivative along coordinate γ (Fréchet derivative on the γ-th basis vector). -/
noncomputable def pd (f : ST → ℝ) (x : ST) (γ : Fin 4) : ℝ :=
  fderiv ℝ f x (Pi.single γ (1 : ℝ))

/-- Christoffel symbols (lower): Γ_αβγ = (1/2)(∂_γ g_αβ + ∂_β g_αγ - ∂_α g_βγ). -/
noncomputable def christoffelLower (M : Metric) (x : ST) (α β γ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (pd (fun x => M.g x α β) x γ + pd (fun x => M.g x α γ) x β - pd (fun x => M.g x β γ) x α)

/-- Christoffel symbols (upper): Γ^γ_αβ = g^γδ Γ_δαβ. -/
noncomputable def christoffelUpper (M : Metric) (x : ST) (γ α β : Fin 4) : ℝ :=
  ∑ δ, M.ginv x γ δ * christoffelLower M x δ α β

/-- The note's tensor G_αβγ = ∂_α g_βγ - ∂_β g_αγ (anti-symmetrizes the first two Christoffel indices). -/
noncomputable def Gtensor (M : Metric) (x : ST) (α β γ : Fin 4) : ℝ :=
  pd (fun x => M.g x β γ) x α - pd (fun x => M.g x α γ) x β

/-- Covariant derivative of a covector: ∇_α A_β = ∂_α A_β - Γ^γ_βα A_γ. -/
noncomputable def covD (M : Metric) (A : ST → Fin 4 → ℝ) (x : ST) (α β : Fin 4) : ℝ :=
  pd (fun x => A x β) x α - ∑ γ, christoffelUpper M x γ β α * A x γ

end ParticleGR


