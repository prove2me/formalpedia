-- Prove2me | Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:43.688554+00:00
-- url     : https://prove2.me/theorems/913cd454-3753-5bd5-b49f-7e05d5317585
-- title:
--   Level One Uniformizer Coeff Vanish
-- statement:
--   Definitions and structural lemmas for Level One Uniformizer Coeff Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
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
open Classical
namespace Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
structure Comparison₂ : Prop where
  hEq : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
    W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (levB T i ζ x k)
  hsupp : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)), ∃ m : ℤ, ∀ k < m, levB T i ζ x k = 0
  hcmp : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (x : ↥(W.N T)),
    W.cmp T ((letE i : LetA O n) • x) = levB T i 1 x 0
  hΓ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (x : ↥(W.N T))
    (hx : W.γD T W.gam (x : W.DD T) ∈ W.N T) (k : ℤ),
    levB T i 1 ⟨W.γD T W.gam (x : W.DD T), hx⟩ k = (algebraMap O LL (W.χΓ W.gam : O)) ^ k • levB T i 1 x k
  hφ : Formalism.MainNotions.UnusedSlot80.LevR.LevBφ W levB
  hlevφ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
    W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f)
  hneg : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (x : ↥(W.N T)) (k : ℤ), k < 0 →
    levB T i 1 ((letE i : LetA O n) • x) k = 0
variable {W levB}
variable [IsDomain O]
variable (W levB) in

def ExpFrame0 : Prop :=
  ∀ (A : ArcP n), A.OK → ∀ c' ∈ A.cuts, ∀ (T : LocLat G Qp LL O), Win W A T →
    ∀ {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL), IsHor W T c' b sol →
    ∀ (e : ℕ) (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ (M κ : ℕ) (j : Fin d) (Hh : W.DD T),
    IsHorTr W T b sol M κ j Hh → ∀ (m : ℕ)
    (hZ : W.q ^ m • W.φD T (abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) Hh) ∈ W.N T),
    ∀ r : ℤ, r < (((PD.p - 1) * M : ℕ) : ℤ) + m →
      levB T (c' + ((e + 1 : ℕ) : ZMod n)) ζ ⟨_, hZ⟩ r =
        smulS (W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ (W.q ^ m * W.φA (abelian₂ W A (c' + (e : ZMod n)) e)))
          (fun k => if k = 0 then ((PD.p : LL) ^ κ) •
            ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ (e + 1)) (cmpD W T (b j)) else 0) r
variable (W levB) in

def ExpNoNeg0 : Prop :=
  ∀ (A : ArcP n), A.OK → ∀ c' ∈ A.cuts, ∀ (T : LocLat G Qp LL O), Win W A T →
    ∀ (e : ℕ) (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ y : W.DD T, Formalism.MainNotions.LiftingTheory.InNΔi W T c' y → ∀ (m : ℕ)
    (hZ : W.q ^ m • W.φD T (abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y) ∈ W.N T),
    ∀ r : ℤ, r < m → levB T (c' + ((e + 1 : ℕ) : ZMod n)) ζ ⟨_, hZ⟩ r = 0
end Formalism.MainNotions.UnusedSlot80.LevE
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
end Formalism.MainNotions.UnusedSlot80


