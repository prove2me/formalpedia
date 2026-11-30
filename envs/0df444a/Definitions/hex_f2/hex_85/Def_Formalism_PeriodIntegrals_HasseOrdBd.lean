-- Prove2me | Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
-- name    : Formalism_PeriodIntegrals_HasseOrdBd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:55.743055+00:00
-- url     : https://prove2.me/theorems/f2857c36-1504-5954-8728-d59cdfce061a
-- title:
--   Hasse Ord Bd
-- statement:
--   Definitions and structural lemmas for Hasse Ord Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HasseOrdBd.lean

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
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
def PI.HasseOrdBd : Prop :=
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (Q : LocalPointData G la) (S : Scal B) (T : ℕ),
    PublishedIntClos → Q.InCurve → Q.InTie S → (∀ k, G.w k ∈ X.WWc S.sW wL) →
    ∀ (f : B.Cusp j (addL wF wL T)) (β : Idx D j G.N →₀ ℕ), (β.sum fun _ n => n) ≤ a0 D j T - 1 →
    ∀ (hx : hasse X la G.w β (frac X la G.w T (emb X la G.N (X.inc _ f))) ∈ HK X la G.w wF) (ζ : PtsG G la),
      (ep (unifO X la G.N) ζ : EReal) *
          (X.vAt la (Q.y ζ) (X.inc _ f) - (T : EReal) * X.depth S.sW wL la (Q.y ζ)) ≤
        toE (Q.ordA ζ (toA0K X la G.w wF ⟨hasse X la G.w β (frac X la G.w T (emb X la G.N (X.inc _ f))), hx⟩))


