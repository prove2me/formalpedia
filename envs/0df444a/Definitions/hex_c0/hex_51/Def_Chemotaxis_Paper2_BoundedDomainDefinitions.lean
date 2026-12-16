-- Prove2me | Definitions.hex_c0.hex_51.Def_Chemotaxis_Paper2_BoundedDomainDefinitions
-- name    : Chemotaxis_Paper2_BoundedDomainDefinitions
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:57.744014+00:00
-- url     : https://prove2.me/theorems/c0518949-ada0-5faa-92f0-d8685c8c1463
-- title:
--   Abstract Data for a Smooth Bounded Neumann Domain
-- statement:
--   The data describe a smooth bounded domain $\Omega$ with boundary $\partial\Omega$ in an abstract space $X$. They specify its volume and assign a supremum norm, an infimum, and an integral to real-valued spatial fields $f\colon X\to\mathbb R$. They also assign pointwise values for the gradient magnitude $|\nabla f|$, the Laplacian $\Delta f$, and the normal derivative $\partial_\nu f$. Time differentiation assigns $\partial_t w(t,x)$ to a field $w\colon\mathbb R\times X\to\mathbb R$ at a real time $t$ and a point $x\in X$. For a chemotaxis parameter tuple $\theta$, two spatial fields $f,g$, and a real exponent $p$, the chemotaxis divergence and the scalar cross-diffusion energy contribution have the respective forms
--   $$
--   \mathcal D_\theta(f,g)(x)\in\mathbb R,\qquad \mathcal E_{\theta,p}(f,g)\in\mathbb R.
--   $$
--   An admissibility condition applies to a single initial field, and a classical regularity condition applies to a pair of time-dependent fields for a given real time horizon.
--
--   These data provide the spatial operations and conditions needed to state the chemotaxis equations in the interior, formulate Neumann conditions on the boundary, and express the cross-diffusion contribution in energy estimates. The data do not themselves impose the equations or boundary conditions.
-- source:
--   Chemotaxis/Paper2/BoundedDomainDefinitions.lean, lines 9-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2
/-- Abstract data for the smooth bounded Neumann domain used in Paper2.

  The differential operators are intentionally bundled here: the statement layer
  can express the paper PDE now, while later analytic work can instantiate these
  fields for a concrete smooth bounded domain in `ℝ^N`.
-/
structure BoundedDomainData where
  Point : Type
  inside : Set Point
  boundary : Set Point
  volume : ℝ
  supNorm : (Point → ℝ) → ℝ
  infValue : (Point → ℝ) → ℝ
  integral : (Point → ℝ) → ℝ
  gradNorm : (Point → ℝ) → Point → ℝ
  timeDeriv : (ℝ → Point → ℝ) → ℝ → Point → ℝ
  laplacian : (Point → ℝ) → Point → ℝ
  chemotaxisDiv : CM2Params → (Point → ℝ) → (Point → ℝ) → Point → ℝ
  crossDiffusionEnergyTerm : CM2Params → ℝ → (Point → ℝ) → (Point → ℝ) → ℝ
  normalDeriv : (Point → ℝ) → Point → ℝ
  initialAdmissible : (Point → ℝ) → Prop
  classicalRegularity : ℝ → (ℝ → Point → ℝ) → (ℝ → Point → ℝ) → Prop
end Chemotaxis.Paper2
end
end


