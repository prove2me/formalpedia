-- Prove2me | Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:22:39.029438+00:00
-- url     : https://prove2.me/theorems/98c178f5-2052-551c-bcb4-1f5a42921a90
-- title:
--   Exists Global Family Quotient Bounded
-- statement:
--   Definitions and structural lemmas for Exists Global Family Quotient Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyQuotientBounded.lean

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
section LinAlgQ
end LinAlgQ
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
section Unchanged
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
example : ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF) =
    ⟨G0.N, G0.w, G0.del, G0.th', G0.rz, G0.alz, G0.th0, G0.zc, rq, th, G0.iet, G0.et, G0.mx⟩ := rfl
example (la : HeightOneSpectrum (𝓞 B.KO)) :
    PtsG ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF) la = PtsG G0 la := rfl
def LocalPointData.reQ {G0 : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G0 la) (rq : ℕ) (th : Fin rq → B.Mlat j ka) :
    LocalPointData ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF) la :=
  ⟨Q.y, Q.g0, Q.c⟩
variable {G0} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G0 la)
end Unchanged
end Formalism.MainNotions.Gaps.EtaleWeightGaps


