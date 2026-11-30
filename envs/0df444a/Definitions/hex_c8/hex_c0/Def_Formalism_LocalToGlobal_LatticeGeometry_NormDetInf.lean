-- Prove2me | Definitions.hex_c8.hex_c0.Def_Formalism_LocalToGlobal_LatticeGeometry_NormDetInf
-- name    : Formalism_LocalToGlobal_LatticeGeometry_NormDetInf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:36:11.221977+00:00
-- url     : https://prove2.me/theorems/c8c048b2-e458-52c1-ae69-c5af807a8ccf
-- title:
--   Norm Det Inf
-- statement:
--   Definitions and structural lemmas for Norm Det Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/NormDetInf.lean

import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Geo
structure CxPkg (Tau : Type) [Fintype Tau] (N j : ℕ) (Comp : Type) [Fintype Comp] where

  Γ : Comp → Subgroup (Tau → GL (Fin j ⊕ Fin (N - j)) ℂ)
  Γ_le : ∀ c, Γ c ≤ Formalism.DegreeFormula.UpqI Tau j (N - j)

  volC : Comp → ℝ
  volC_pos : ∀ c, 0 < volC c

  rfn : (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ
  rfn_ge : ∀ z, Real.exp 1 ≤ rfn z

  hLo : (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ
  hUp : (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ
  hLo_le : ∀ z, 0 < hLo z ∧ hLo z ≤ hUp z

  connN : (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ
  curvN : (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ

  normDetInf : Tau → (Σ c, XCc Tau j (N - j) (Γ c)) → ℝ
namespace CxPkg
variable {Tau : Type} [Fintype Tau] {N j : ℕ} {Comp : Type} [Fintype Comp] (X : CxPkg Tau N j Comp)
def XC : Type := Σ c, XCc Tau j (N - j) (X.Γ c)
def compOf : X.XC → Comp := Sigma.fst
def vol : ℝ := ∑ c, X.volC c
def chern : MvPolynomial (DV.Rt Tau N) ℝ →ₗ[ℝ] ℝ := chernOf Tau N X.vol
end CxPkg
end Formalism.L2.Geo


