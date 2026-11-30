-- Prove2me | Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:55:33.523405+00:00
-- url     : https://prove2.me/theorems/d51c98f7-0f68-41cd-8785-f1944b2ca65b
-- title:
--   Splitting Of Exactness And Data
-- statement:
--   Definitions and structural lemmas for Splitting Of Exactness And Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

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
namespace Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def SplitLift : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ A : ArcP n, A.OK →
  ∀ (T₂ Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L),
    Win W A T₂ → IsCrys PD Y.ρ → IsSESLat (Qp := Qp) ι π →
    ∀ rr : ℕ, (∀ c ∈ A.cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W π c (Formalism.MainNotions.LiftingTheory.lp W rr)) →
    ∀ e : W.DD W.one, e ∈ W.N W.one → W.N W.one = Submodule.span (LetA O n) {e} →
      W.φD W.one e = e → (∀ g, W.γD W.one g e = e) → ∀ b : O,
    ∃ (xt : W.DD Y) (y z : W.DD T₂) (w τ : ZMod n → W.DD T₂),
      (∀ δ ∈ W.DelF, W.γD Y δ xt = xt) ∧
      W.map π xt = (b * ((PD.p : ℕ) : O) ^ (rr + A.σ PD.p)) • e ∧
      W.map ι y = W.φD Y xt - xt ∧ W.map ι z = W.γ Y xt - xt ∧
      (y, z) ∈ W.wachCocyclesDelta T₂ ∧ InFN W T₂ (W.π₀ ^ A.M PD.p) z ∧
      (∀ c ∈ A.cuts, InI W T₂ c (w c) ∧
        InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) 1 (abelian₂ W A c (A.len c) • w c) ∧
        IsTr W A T₂ c (w c) (τ c) ∧
        ∃ p ∈ Pp W Y (c - ((A.len c : ℕ) : ZMod n)) (A.len c), ∃ x ∈ W.Nl Y c, W.map ι (w c) = p - x) ∧
      ∑ c ∈ A.cuts, (lA W ^ A.σ PD.p • ((W.φD T₂) ^ A.j) (w c) - τ c) = lA W ^ A.σ PD.p • y
def SplitShape : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ A : ArcP n, A.OK →
  ∀ (T₂ Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L),
    Win W A T₂ → IsCrys PD Y.ρ → IsSESLat (Qp := Qp) ι π → ∀ c ∈ A.cuts, ∀ w : W.DD T₂,
    InI W T₂ c w →
    InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) 1 (abelian₂ W A c (A.len c) • w) →
    (∃ p ∈ Pp W Y (c - ((A.len c : ℕ) : ZMod n)) (A.len c), ∃ x ∈ W.Nl Y c, W.map ι w = p - x) →
    ∀ (d : ℕ) (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL),
      IsHor W T₂ (c - ((A.len c : ℕ) : ZMod n)) b sol → PoleOK W A T₂ c b sol w
def SplitLiftL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => SplitLift ((HW l).W K 1 LL hG)
def SplitShapeL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => SplitShape ((HW l).W K 1 LL hG)
end Formalism.MainNotions.UnusedSlot80.Split
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.UnusedSlot80
noncomputable section
open Classical
namespace Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def DDExact : Prop :=
  ∀ (T₂ Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L),
    IsCrys PD T₂.ρ → IsCrys PD Y.ρ → IsSESLat (Qp := Qp) ι π →
    (∀ x, W.map π (W.map ι x) = 0) ∧ (∀ x, W.map ι x = 0 → x = 0) ∧
      ∀ u, W.map π u = 0 → ∃ x, W.map ι x = u
def xsh (A : ArcP n) {T₂ Y : LocLat G Qp LL O} (ι : LatHom T₂.L Y.L) (x : ZMod n → W.DD Y)
    (τ₂ : ZMod n → W.DD T₂) (c : ZMod n) : W.DD Y :=
  lA W ^ A.σ PD.p • ((W.φD Y) ^ A.j) (x c) - W.map ι (τ₂ c)
def CutData : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ A : ArcP n, A.OK →
  ∀ (T₂ Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L),
    Win W A T₂ → IsCrys PD Y.ρ → IsSESLat (Qp := Qp) ι π →
    ∀ rr : ℕ, (∀ c ∈ A.cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W π c (Formalism.MainNotions.LiftingTheory.lp W rr)) →
    ∀ e : W.DD W.one, e ∈ W.N W.one → W.N W.one = Submodule.span (LetA O n) {e} →
      W.φD W.one e = e → (∀ g, W.γD W.one g e = e) → ∀ b : O,
    ∃ (x : ZMod n → W.DD Y) (τ₂ m : ZMod n → W.DD T₂), ∀ c ∈ A.cuts,
      x c ∈ W.Nl Y c ∧
      W.map π (x c) = (b * ((PD.p : ℕ) : O) ^ rr) • ((letE c : LetA O n) • e) ∧
      xsh W A ι x τ₂ c ∈ Pp W Y c A.j ∧
      (∀ δ ∈ W.DelF, W.γD Y δ (xsh W A ι x τ₂ c) = xsh W A ι x τ₂ c) ∧
      m c ∈ W.NΔ T₂ ∧
      W.γ Y (xsh W A ι x τ₂ c) - xsh W A ι x τ₂ c = W.map ι (W.π₀ ^ A.M PD.p • m c) ∧
      ∀ w : W.DD T₂, W.map ι w = ((W.φD Y) ^ (A.len c - A.j))
          (xsh W A ι x τ₂ (c - ((A.len c : ℕ) : ZMod n))) - lA W ^ A.σ PD.p • x c →
        InI W T₂ c w ∧
        InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) 1 (abelian₂ W A c (A.len c) • w) ∧
        IsTr W A T₂ c w (-(lA W ^ A.σ PD.p • τ₂ c))
def DDExactL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => DDExact ((HW l).W K 1 LL hG)
def CutDataL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => CutData ((HW l).W K 1 LL hG)
end Formalism.MainNotions.UnusedSlot80.Split
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.UnusedSlot80


