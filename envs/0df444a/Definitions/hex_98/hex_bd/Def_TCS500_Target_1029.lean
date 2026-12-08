-- Prove2me | Definitions.hex_98.hex_bd.Def_TCS500_Target_1029
-- name    : TCS500_Target_1029
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:56.994479+00:00
-- url     : https://prove2.me/theorems/98bd757d-2f05-5f1c-9fb9-ca49565a0dd0
-- title:
--   Quantitative triangle removal · formal model (TCS-1029)
-- statement:
--   Formal definitions for the TCS-1029 problem on Quantitative triangle removal. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-1029. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-1029

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

set_option autoImplicit true

namespace TCS500.Full.D
noncomputable section
open Classical
open scoped BigOperators
def trianglePattern : UG 3 := fun i j => decide (i ≠ j)

def quasipolynomialTriangleRemoval : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1/2 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n ≥ 1, ∀ G : UG n,
    AtlasA.simple G →
    (∀ J : UG n, AtlasA.simple J → AtlasA.subgraph J G →
      ¬copyOn trianglePattern J Finset.univ → ε * (n : ℝ)^2 ≤ (differentEdges G J : ℝ)) →
    (n : ℝ)^3 * Real.exp (-C * (Real.log (1/ε))^2) ≤
      (countTrue (fun S : Finset (Fin n) => S.card = 3 ∧ copyOn trianglePattern G S) : ℝ)
end
end TCS500.Full.D

noncomputable def TCS500_Target_1029 : Prop := TCS500.Full.D.quasipolynomialTriangleRemoval


