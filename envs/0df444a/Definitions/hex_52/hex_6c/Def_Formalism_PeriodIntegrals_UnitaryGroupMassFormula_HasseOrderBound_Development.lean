-- Prove2me | Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:16.92506+00:00
-- url     : https://prove2.me/theorems/526c1674-fd94-5488-84c8-a4b88bf82e37
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/Development.lean

import Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace PI.HasseOrdBdW
def wi {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
    {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) : Lc X la w := w0inv X la w
def S1 : Prop :=
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
    {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (T : ℕ) (β : Idx D j N →₀ ℕ),
    ∃ m : ℤ, (m ≠ 0 → ∑ k, β (0, k) = β.sum fun _ n => n) ∧
      hasse X la w β (wi X la w ^ T) =
        (m : Lc X la w) * algebraMap (Rp X la N) (Lc X la w) (∏ k, emb X la N (X.inc wL (w k)) ^ β (0, k)) *
          wi X la w ^ (T + β.sum fun _ n => n)
def S2 : Prop :=
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
    (y : X.Pt la) {N : ℕ} {wL wF : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (d : ℝ),
    (∀ k, (d : EReal) ≤ X.vAt la y (X.inc wL (w k))) →
    ∀ (m : ℕ) (g : B.Cusp j (addL wF wL m)) (e : Fin N → ℕ) (n : ℕ), ∑ k, e k = n →
    ∃ g' : B.Cusp j (addL wF wL (m + n)),
      X.inc _ g * ∏ k, X.inc wL (w k) ^ e k = X.inc _ g' ∧
      X.vAt la y (X.inc _ g) + (((n : ℝ) * d : ℝ) : EReal) ≤ X.vAt la y (X.inc _ g')
def S3 : Prop :=
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (Q : LocalPointData G la),
    PublishedIntClos → Q.InCurve → ∀ ζ : PtsG G la,
      Q.ordA ζ 0 = ⊤ ∧ ∀ (m : ℤ) (v : SectionSheafQuotient X la G.w wF), Q.ordA ζ v ≤ Q.ordA ζ (m • v)
def S4 : Prop :=
  ∀ (e : ℕ) (vf vg : EReal) (d : ℝ) (T n : ℕ), vf ≠ ⊥ → vf + (((n : ℝ) * d : ℝ) : EReal) ≤ vg →
    (e : EReal) * (vf - (T : EReal) * (d : EReal)) ≤ (e : EReal) * (vg - ((T + n : ℕ) : EReal) * (d : EReal))
end PI.HasseOrdBdW


