-- Prove2me | Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
-- name    : Formalism_PeriodIntegrals_HasseJidPow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:16.650696+00:00
-- url     : https://prove2.me/theorems/c8f82e6d-f0ad-558a-af7f-effd6daafee2
-- title:
--   Hasse Jid Pow
-- statement:
--   Definitions and structural lemmas for Hasse Jid Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HasseJidPow.lean

import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps
def PI.HasseJidPow : Prop :=
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
    {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (u : WeightFamilies.Wt D j) (β : Idx D j N →₀ ℕ) (a : ℕ)
    (x : Lw X la w),
    x ∈ JHfr X la w u a → hasse X la w β x ∈ JHfr X la w u (a - β.sum fun _ n => n)


