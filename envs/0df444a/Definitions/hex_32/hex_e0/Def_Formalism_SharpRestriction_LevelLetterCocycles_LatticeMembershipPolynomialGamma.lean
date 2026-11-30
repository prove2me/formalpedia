-- Prove2me | Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:24:05.662247+00:00
-- url     : https://prove2.me/theorems/32e06643-661b-554d-998e-809d1414278c
-- title:
--   Lattice Membership Polynomial Gamma
-- statement:
--   Definitions and structural lemmas for Lattice Membership Polynomial Gamma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section Fil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
end Fil
section W
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def τOver (hb : Function.Bijective (algebraMap K₀ K)) (i : ZMod n) : K →ₐ[Qp] LL :=
  (W.emb i).comp ((AlgEquiv.ofBijective (IsScalarTower.toAlgHom Qp K₀ K) hb).symm : K →ₐ[Qp] K₀)
end W
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
def dExp : Formalism.MainNotions.LocalTheoryWindows.LT → ℕ
  | .up b => b
  | _ => 0
def nExp (G₀ S : ℕ) : Formalism.MainNotions.LocalTheoryWindows.LT → ℕ
  | .thin => G₀
  | .up _ => 0
  | .down b => b + S
def αNN (G₀ S : ℕ) : Formalism.MainNotions.LocalTheoryWindows.LT → ℤ
  | .thin => (G₀ : ℤ)
  | .up b => -(b : ℤ)
  | .down b => (b : ℤ) + S
section W
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
end W
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
section W
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
section Sec
variable {a : ZMod n} {e : ℕ} {d : ℕ} {cond : (ℕ → ℤ) → (Fin d → O) → Prop}
end Sec
section NL
variable (T : LocLat G Qp LL O) (A : ArcP n) (a : ZMod n) (e : ℕ) {d : ℕ} (b : Fin d → W.DD T)
end NL
end W
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def Situ (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n)
    (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W ∧ 5 ≤ PD.p ∧ A.OK ∧ Win W A T₂ ∧
    (∀ i, (A.ty i).thick → Formalism.MainNotions.TruncatedSeriesCountingBounds.lowCount W T₂ i A.η ≤ m) ∧ c ∈ A.cuts
def FrameOK {PD : PeriodData G Qp K₀ K B BdR} (W : LocWach PD LL O v n) (A : ArcP n) (m : ℕ)
    (T₂ : LocLat G Qp LL O) (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂)
    (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d)) : Prop :=
  IsHor W T₂ (c - ((A.len c : ℕ) : ZMod n)) b sol ∧
    Rst.card ≤ m * Formalism.MainNotions.LocalTheoryWindows.ro A.ty A.len c ∧
    (∀ k ∉ Rst, ∀ s < A.len c, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs →
      dv W T₂ (A.len c) b (Pi.single k 1) ∈ FilS W T₂ c s bs) ∧
    (∀ s < A.len c, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.down bs →
      FilS W T₂ c s (-(A.η : ℤ)) ≤
        Submodule.span LL ((fun k : Fin d => dv W T₂ (A.len c) b (Pi.single k 1)) '' (Rst : Set (Fin d))))
def UnivFrameCore (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n) :
    Prop :=
  ∀ (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n), Situ PD W A m T₂ c →
    ∃ (d : ℕ) (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d)),
      FrameOK W A m T₂ c b sol Rst
def UnivSecCore (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n) :
    Prop :=
  ∀ (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n), Situ PD W A m T₂ c →
  ∀ (d : ℕ) (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d)),
    FrameOK W A m T₂ c b sol Rst →
    ∀ w, InI W T₂ c w → InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) 1
        (abelian₂ W A c (A.len c) • w) → PoleOK W A T₂ c b sol w →
      ∃ f : Fin d → W.EE, (∀ k, InFr W c 1 (abelian₂ W A c (A.len c)) (f k)) ∧
        RepVV W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) (A.M PD.p) (abelian₂ W A c (A.len c)) b sol
          (lA W ^ A.σ PD.p • w) f ∧
        (∀ k ∉ Rst,
          InFr W c 1 (mmDen W A c) (f k) ∧
          InFr W c (W.π₀ * downB W A c) (mmDen W A c) (W.γE W.gam (f k) - f k) ∧
          InFr W c (W.π₀ * nnNum W A c) (nnDen W A c)
            (W.γE W.gam (PPγ W (A.len c) (A.JS c) (f k)) - PPγ W (A.len c) (A.JS c) (f k)) ∧
          InFr W c 1 (nnDen W A c) (PPγ W (A.len c) (A.JS c) (f k)) ∧
          ∀ s < A.len c, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.down bs →
            ∃ (κ : ℕ) (x : O), InFr W c (ps W s ^ (bs + A.S)) (nnDen W A c)
              (lE W κ * PPγ W (A.len c) (A.JS c) (f k) -
                algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x)) ∧
        InvNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b f
def UnivGenCore (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n) :
    Prop :=
  ∀ (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n), Situ PD W A m T₂ c →
  ∀ (d : ℕ) (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d)),
    FrameOK W A m T₂ c b sol Rst →
    ∃ (g₀ : ℕ) (J : Fin g₀ → Fin d → W.EE), g₀ ≤ m * Formalism.MainNotions.LocalTheoryWindows.ro A.ty A.len c * (A.len c + 1) ∧
      (∀ i, (∀ k, InFr W c 1 (abelian₂ W A c (A.len c)) (J i k)) ∧ (∀ k ∉ Rst, J i k = 0) ∧
        InvNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b (J i)) ∧
      ∀ f : Fin d → W.EE, (∀ k, InFr W c 1 (abelian₂ W A c (A.len c)) (f k)) → (∀ k ∉ Rst, f k = 0) →
        InvNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b f →
        ∃ (o : Fin g₀ → O) (g : Fin d → W.EE), InNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b g ∧
          ∀ k, f k - ∑ i, algebraMap O W.EE (o i) * J i k = algebraMap (LetA O n) W.EE W.π₀ * g k
def UnivLiftCore (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n) :
    Prop :=
  ∀ (A : ArcP n) (m : ℕ) (T₂ : LocLat G Qp LL O) (c : ZMod n), Situ PD W A m T₂ c →
  ∀ (d : ℕ) (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (Rst : Finset (Fin d)),
    FrameOK W A m T₂ c b sol Rst →
    ∀ f : Fin d → W.EE, (∀ k, InFr W c 1 (abelian₂ W A c (A.len c)) (f k)) →
      InvNL W T₂ c (A.len c) (abelian₂ W A c (A.len c)) b f →
      ∃ u, InI W T₂ c u ∧ InFP W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) 1
          (abelian₂ W A c (A.len c) • u) ∧
        RepVV W T₂ (c - ((A.len c : ℕ) : ZMod n)) (A.len c) (A.M PD.p) (abelian₂ W A c (A.len c)) b sol u
          fun k => lE W (A.σ PD.p) * f k
end Core
end Formalism.MainNotions.UnusedSlot80.UnivC
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.UnivC
def UnivFrameL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => ∀ [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)],
    UnivFrameCore ((D.loc l).PD K) ((HW l).W K 1 LL hG)
def UnivSecL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => ∀ [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)],
    UnivSecCore ((D.loc l).PD K) ((HW l).W K 1 LL hG)
def UnivGenL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => ∀ [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)],
    UnivGenCore ((D.loc l).PD K) ((HW l).W K 1 LL hG)
def UnivLiftL (D : D7) (HW : HWOf D.loc) : Prop :=
  AtCaseA fun l _ K LL hG => ∀ [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)],
    UnivLiftCore ((D.loc l).PD K) ((HW l).W K 1 LL hG)
end Formalism.MainNotions.UnusedSlot80


