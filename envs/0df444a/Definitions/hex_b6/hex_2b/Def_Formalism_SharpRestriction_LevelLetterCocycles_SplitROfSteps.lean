-- Prove2me | Definitions.hex_b6.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:58.007949+00:00
-- url     : https://prove2.me/theorems/b62bb012-c9cb-5f4e-8bb1-0e49b1811f4f
-- title:
--   Split ROf Steps
-- statement:
--   Definitions and structural lemmas for Split ROf Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitROfSteps.lean

import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
section Local
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
def WKill {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (ρ : ℕ) : Prop :=
  ∀ c : ZMod n, ∀ y ∈ NcS W T₂ c, ∃ x ∈ NcS W T₁ c, W.map F x = ((PD.p : ℕ) : O) ^ ρ • y
def KerLam {T Tp T'' : LocLat G Qp LL O} (ι : LatHom T.L Tp.L) (π : LatHom Tp.L T''.L)
    (π' Eπ : LetA O n) (h' : ℕ) : Prop :=
  Function.Injective (W.map ι) ∧
  (∀ k : ℕ, ∀ y ∈ PiNS W Tp π' k, W.map π y = 0 → ∃ x ∈ PiNS W T π' k, W.map ι x = y) ∧
  ∀ c : ZMod n,
    (∀ y ∈ LamPS W Tp Eπ h' c, W.map π y = 0 → ∃ x ∈ LamPS W T Eπ h' c, W.map ι x = y) ∧
    (∀ y ∈ NcS W Tp c, W.map π y = 0 → ∃ x ∈ NcS W T c, W.map ι x = y)
def NinLam (T : LocLat G Qp LL O) (Eπ : LetA O n) (h' : ℕ) : Prop :=
  ∀ c : ZMod n, NcS W T c ≤ LamPS W T Eπ h' c
def GradN (T : LocLat G Qp LL O) (π' : LetA O n) (σ M : ℕ) : Prop :=
  ∀ c : ZMod n, ∀ z ∈ PiNS W T π' 1 ⊓ letS W T c, ∃ k ∈ PiNS W T π' 1 ⊓ letS W T c,
    ((PD.p : ℕ) : O) ^ σ • z - (W.γD T W.gamK k - k) ∈ PiNS W T π' M
def FrobPiN (T : LocLat G Qp LL O) (π' : LetA O n) (M : ℕ) : Prop :=
  (∀ x ∈ PiNS W T π' M, W.φD T x ∈ PiNS W T π' M) ∧
    ∀ b ∈ PiNS W T π' M, ∃! x, x ∈ PiNS W T π' M ∧ W.φD T x - x = b
def GamPi (T : LocLat G Qp LL O) (π' : LetA O n) : Prop :=
  ∀ c : ZMod n, ∀ x ∈ NcS W T c, W.γD T W.gamK x - x ∈ PiNS W T π' 1 ⊓ letS W T c
def OneGen : Prop := ∃ e : W.DD W.one, Formalism.MainNotions.ElementDenominator.IsUnitGen W e
end Local
section SplitLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
end SplitLocal
section Record
def wKillR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ (T₁ T₂ : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (F : LatHom T₁.L T₂.L) (h' : ℕ),
      IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → F.Onto →
      (∀ τ, JumpsInV ((D.loc l).PD K) T₁.ρ τ (Set.Icc (-(h' : ℤ)) h')) →
      WKill ((HW l).W K 1 LL hG) F (rhoA l (eK K) h')
def kerLamR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ (T Tp T'' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : LatHom T.L Tp.L) (π : LatHom Tp.L T''.L)
      (h' : ℕ), IsSESLat (Qp := ℚ_[l]) ι π → IsCrys ((D.loc l).PD K) T.ρ →
      IsCrys ((D.loc l).PD K) Tp.ρ → IsCrys ((D.loc l).PD K) T''.ρ →
      (∀ τ, JumpsInV ((D.loc l).PD K) Tp.ρ τ (Set.Icc (-(h' : ℤ)) h')) →
      KerLam ((HW l).W K 1 LL hG) ι π π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h'
def ninLamR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (h' : ℕ), IsCrys ((D.loc l).PD K) T.ρ →
      (∀ τ, JumpsInV ((D.loc l).PD K) T.ρ τ (Set.Icc (-(h' : ℤ)) h')) →
      NinLam ((HW l).W K 1 LL hG) T (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h'
def gradNR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (h' : ℕ), 1 ≤ h' → IsCrys ((D.loc l).PD K) T.ρ →
      GradN ((HW l).W K 1 LL hG) T π' (sigA l (sK l K) h') (MK l K h')
def frobPiNR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (h' : ℕ), 1 ≤ h' → IsCrys ((D.loc l).PD K) T.ρ →
      (∀ τ, JumpsInV ((D.loc l).PD K) T.ρ τ (Set.Icc (-(h' : ℤ)) h')) →
      FrobPiN ((HW l).W K 1 LL hG) T π' (MK l K h')
def gamPiR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL)),
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E →
    ∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL), IsCrys ((D.loc l).PD K) T.ρ →
      GamPi ((HW l).W K 1 LL hG) T π'
def oneGenR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL),
    OneGen ((HW l).W K 1 LL hG)
def extOfR (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K LL : FinExt l) (hG : Good K 1 LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (h' : ℕ), 1 ≤ h' → IsCrys ((D.loc l).PD K) T.ρ →
    (∀ τ, JumpsInV ((D.loc l).PD K) T.ρ τ (Set.Icc (-(h' : ℤ)) h')) →
    ∀ κ ∈ latticeFiniteCocycles ((D.loc l).PD K) T.L,
      ∃ (Tp : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : LatHom T.L Tp.L)
        (π : LatHom Tp.L ((HW l).W K 1 LL hG).one.L),
        Formalism.MainNotions.LiftingTheory.IsExtOf ((HW l).W K 1 LL hG) ι π κ ∧ IsCrys ((D.loc l).PD K) Tp.ρ ∧
        IsCrys ((D.loc l).PD K) ((HW l).W K 1 LL hG).one.ρ ∧
        ∀ τ, JumpsInV ((D.loc l).PD K) Tp.ρ τ (Set.Icc (-(h' : ℤ)) h')
end Record
end Formalism.MainNotions.N.Ln34
end


