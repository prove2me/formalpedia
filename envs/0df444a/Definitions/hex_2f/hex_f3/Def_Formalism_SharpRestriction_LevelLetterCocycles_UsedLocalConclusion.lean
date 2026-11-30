-- Prove2me | Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:29:57.853801+00:00
-- url     : https://prove2.me/theorems/2ff37e53-3bac-431c-9319-c0101c6574dc
-- title:
--   Used Local Conclusion
-- statement:
--   Definitions and structural lemmas for Used Local Conclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UsedLocalConclusion.lean

import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
def DeltaInvariantNormBound (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : CmpOf D.loc D.locA HW F) :
    Prop :=
  WachLatticeFreeGlobal D HW F ∧ P2 D HW F ∧ P3 D HW F C ∧ P4 D HW F C ∧ P5 D HW F ∧ P6 D HW F ∧ P7 D HW F ∧
    P8 D HW F ∧ P9 D HW F ∧ WachCharacterisation D HW F ∧ gammaSemisimpleQuotientGlobal D HW F ∧ Pr2a D HW F ∧ Pr2b D HW F ∧ Pr2c D HW F ∧
    Pr2d D HW F ∧ lem3 D HW F ∧ ConclusionE D HW F
def DeltaInvariantLatticeCriterion {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) : Prop :=
  WachLatticeFree W ∧ P2W W ∧ P3W W ∧ P4W W Pt ∧ P5W W ∧ WachSaturationExactness W ∧ WachCrystallineExtension W ∧ WachMaxJumpBound W ∧ P9W W ∧ WachCharacterisationLattice W
def deltaInvariantLatticeLocal (LT : LocTheory) (HW : HWOf LT) (AI : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (LT l))
    (F : FonOf LT AI HW) (_C : CmpOf LT AI HW F) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    DeltaInvariantLatticeCriterion ((HW l).W K s LL h) (ptK LT HW h)
def deltaInvariantLatticeGlobal (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : CmpOf D.loc D.locA HW F) :
    Prop :=
  deltaInvariantLatticeLocal D.loc HW D.locA F C
def UsedLocalConclusion (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : CmpOf D.loc D.locA HW F) :
    Prop :=
  deltaInvariantLatticeGlobal D HW F C ∧ gammaSemisimpleQuotientGlobal D HW F ∧ prop2 D HW F ∧ lem3 D HW F
section Guard
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def ClKNatG (W : LocWach PD LL O v n) : Prop := (PD.p = 2 → ∃ i : K, i ^ 2 = -1) → W.ClKNat
end Guard
def ClKNatGL (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    ClKNatG ((HW l).W K s LL h)
end Formalism.MainNotions.DeltaInvariantLattices


