-- Prove2me | Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:25:28.714581+00:00
-- url     : https://prove2.me/theorems/e41fb2f3-dd8f-4981-bcb6-393245ec9c3d
-- title:
--   Lat Of Lam St
-- statement:
--   Definitions and structural lemmas for Lat Of Lam St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/LatOfLamSt.lean

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
def SpanAt {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (ka : WeightFamilies.Wt D j) : Prop :=
  Submodule.span B.KO ((X.shortTh ka : Submodule (𝓞 B.KO) (B.Cusp j ka)) : Set (B.Cusp j ka)) = ⊤
def LatOfLamSt : Prop :=
  ∀ (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j)
    (large₂ : SizeData₂ D) (C A : ℝ), (∀ i, 0 < D.host.g i) → S.sK ≠ 0 →
    (∀ F : B.Cusp j ka, F ∈ B.Mlat j ka → F ≠ 0 →
      -(WeightFamilies.PP0v D large₂ C A * (1 + Real.log ka.size) * ka.size) ≤ WeightFamilies.meanLogSup B F) →
    SpanAt X ka → H2 X S ka wL wF → Submodule.IsLattice B.KO (B.Mlat j ka)
end ReciprocityTheory.ChartRestriction.G.PullbackSections


