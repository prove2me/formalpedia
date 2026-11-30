-- Prove2me | Definitions.hex_0a.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFromAlt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFromAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:05:52.657829+00:00
-- url     : https://prove2.me/theorems/0a316a93-059d-58f5-a354-5d81f29198c0
-- title:
--   Pi Ball From Alt
-- statement:
--   Definitions and structural lemmas for Pi Ball From Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/PiBallFromAlt.lean

import Definitions.hex_33.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_GradedCoef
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
namespace PI.PoleLengthCount
def PiLen : Prop :=
  ∀ (R M ι : Type) [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] (P Q : Submodule R M), Q ≤ P →
    Module.length R (↥(Submodule.pi Set.univ fun _ : ι => P) ⧸
        (Submodule.pi Set.univ fun _ : ι => Q).comap (Submodule.pi Set.univ fun _ : ι => P).subtype) =
      (Fintype.card ι : ℕ∞) * Module.length R (↥P ⧸ Q.comap P.subtype)
def BallQuot : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (A : Type) [CommRing A] [IsReduced A] [Algebra O A] [Algebra K A] [IsScalarTower O K A] [FiniteDimensional K A]
    (ϖ : O), Irreducible ϖ → Module.Finite O ↥(As O A) → ∀ [∀ ζ : Pts O A, IsDVRAt ζ],
    ∀ (V : Type) [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V] [Module O V]
      [IsScalarTower O A V] (e : V), IsGen A e → ∀ (c : Pts O A → ℤ) (m : Pts O A → ℕ),
      Module.length O (↥(ballO ϖ e (fun ζ => c ζ + m ζ)) ⧸
          (ballO ϖ e c).comap (ballO ϖ e (fun ζ => c ζ + m ζ)).subtype) =
        ((∑ᶠ ζ : Pts O A, m ζ * fdeg ζ : ℕ) : ℕ∞)
def PiBallFrom : Prop :=
  PiLen → BallQuot →
  ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (Q : LocalPointData G la) (S : Scal B) (CRm : ℝ) (T e : ℕ) (c : ℝ),
    Q.Ok S CRm T c → PiBallLen G la Q (Q.mm S T e)
end PI.PoleLengthCount


