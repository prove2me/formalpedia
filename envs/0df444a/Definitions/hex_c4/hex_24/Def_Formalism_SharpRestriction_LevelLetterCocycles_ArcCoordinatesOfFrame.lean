-- Prove2me | Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:14:35.913057+00:00
-- url     : https://prove2.me/theorems/c4243b41-c75b-5156-8672-7fea33952fb0
-- title:
--   Arc Coordinates Of Frame
-- statement:
--   Definitions and structural lemmas for Arc Coordinates Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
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
namespace Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open TensorProduct
def ArcHyp (P : Formalism.MainNotions.ArcLiftingSetup.ArcP n → ZMod n → ℕ → ∀ (T : LocLat G Qp LL O) (d : ℕ),
      (Fin d → W.DD T) → (Fin d → ℕ → Fin d → LL) → Prop) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ A : Formalism.MainNotions.ArcLiftingSetup.ArcP n, A.OK → ∀ c ∈ A.cuts, ∀ e : ℕ,
    A.j ≤ e → e ≤ A.len c → ∀ T : LocLat G Qp LL O, Formalism.MainNotions.ArcLiftingSetup.Win W A T →
      ∀ (d : ℕ) (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL),
        Formalism.MainNotions.ArcLiftingSetup.IsHor W T (c - ((A.len c : ℕ) : ZMod n)) b sol →
          P A (c - ((A.len c : ℕ) : ZMod n)) e T d b sol
def FrameBasis (_A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (_sol : Fin d → ℕ → Fin d → LL) : Prop :=
  LinearIndependent LL (fun k : Fin d => Formalism.MainNotions.ArcLiftingSetup.dv W T e b (Pi.single k 1)) ∧
    Submodule.span LL (Set.range fun k : Fin d => Formalism.MainNotions.ArcLiftingSetup.dv W T e b (Pi.single k 1)) =
      DcrisL PD T.ρ (W.emb (c' + (e : ZMod n)))
def SecOfP (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) : Prop :=
  ∀ x, Formalism.MainNotions.ArcLiftingSetup.InFP W T c' e 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x) →
    ∃ f, (∀ k, Formalism.MainNotions.ArcLiftingSetup.InFr W (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) (f k)) ∧
      Formalism.MainNotions.ArcLiftingSetup.RepVV W T c' e (A.M PD.p) (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b sol
        (Formalism.MainNotions.ArcLiftingSetup.lA W ^ A.σ PD.p • x) f
def POfSec (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) : Prop :=
  ∀ f : Fin d → W.EE,
    (∀ k, Formalism.MainNotions.ArcLiftingSetup.InFr W (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) (f k)) →
    ∃ x, Formalism.MainNotions.ArcLiftingSetup.InFP W T c' e 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x) ∧
      Formalism.MainNotions.ArcLiftingSetup.RepVV W T c' e (A.M PD.p) (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b sol x
        fun k => Formalism.MainNotions.ArcLiftingSetup.lE W (A.σ PD.p) * f k
def SecOfN (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) : Prop :=
  ∀ x, Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 x →
    ∃ f, Formalism.MainNotions.ArcLiftingSetup.InNL W T (c' + (e : ZMod n)) e (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b f ∧
      Formalism.MainNotions.ArcLiftingSetup.RepVV W T c' e (A.M PD.p) (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b sol
        (Formalism.MainNotions.ArcLiftingSetup.lA W ^ A.σ PD.p • x) f
def NOfSec (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) : Prop :=
  ∀ f, Formalism.MainNotions.ArcLiftingSetup.InNL W T (c' + (e : ZMod n)) e (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b f →
    ∃ x, Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 x ∧
      Formalism.MainNotions.ArcLiftingSetup.RepVV W T c' e (A.M PD.p) (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b sol x
        fun k => Formalism.MainNotions.ArcLiftingSetup.lE W (A.σ PD.p) * f k
def SecCrit (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c' : ZMod n) (e : ℕ) (T : LocLat G Qp LL O) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) : Prop :=
  ∀ x (k : ℕ) f, Formalism.MainNotions.ArcLiftingSetup.InFP W T c' e 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x) →
    Formalism.MainNotions.ArcLiftingSetup.RepVV W T c' e (A.M PD.p) (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) b sol
      (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • x) f →
    (∀ m, Formalism.MainNotions.ArcLiftingSetup.InFr W (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) (f m)) →
    (Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 x ↔
      ∃ κ : ℕ, Formalism.MainNotions.ArcLiftingSetup.SecIn W (c' + (e : ZMod n)) e
        (Formalism.MainNotions.ArcLiftingSetup.condNN W T (c' + (e : ZMod n)) e b) fun m => Formalism.MainNotions.ArcLiftingSetup.lE W κ * f m)
def ArcFrame : Prop :=
  ArcHyp W (FrameBasis W) ∧ ArcHyp W (SecOfP W) ∧ ArcHyp W (POfSec W) ∧ ArcHyp W (SecOfN W) ∧
    ArcHyp W (NOfSec W) ∧ ArcHyp W (SecCrit W)
end Formalism.MainNotions.UnusedSlot80.ArcC
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
def ArcFrameL (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
    ArcC.ArcFrame ((HW l).W K 1 LL hG)
end Formalism.MainNotions.UnusedSlot80


