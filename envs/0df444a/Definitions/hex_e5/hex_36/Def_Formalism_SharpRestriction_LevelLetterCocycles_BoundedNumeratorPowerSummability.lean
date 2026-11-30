-- Prove2me | Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:15:47.178058+00:00
-- url     : https://prove2.me/theorems/e5367eb2-d194-58f2-b9ea-534c02e61720
-- title:
--   Bounded Numerator Power Summability
-- statement:
--   Definitions and structural lemmas for Bounded Numerator Power Summability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WachCoordinates
end Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section KillerBridge
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def Pi0Stable : Prop := ∀ g : W.Gam, ∃ u ∈ W.AΔ, W.γA g W.π₀ = W.π₀ * u
def piN (T : LocLat G Qp LL O) : Submodule O (W.DD T) where
  carrier := mulSet W T W.π₀ (W.NΔ T)
  zero_mem' := ⟨0, (W.NΔ T).zero_mem, (smul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨y₁, h₁, rfl⟩ ⟨y₂, h₂, rfl⟩
    exact ⟨y₁ + y₂, (W.NΔ T).add_mem h₁ h₂, (smul_add _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨y, h, rfl⟩
    exact ⟨c • y, (W.NΔ T).smul_mem c h, smul_comm _ _ _⟩
end KillerBridge
end Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
def tyA {n : ℕ} (b η : ℕ) (typ : ZMod n → Bool) (sz : ZMod n → ℕ) (i : ZMod n) : LT :=
  if b ≤ sz i ∧ sz i ≤ b + η then (if typ i then LT.up (sz i) else LT.down (sz i)) else LT.thin
def hA {n : ℕ} (b w S η : ℕ) (sz : ZMod n → ℕ) : ℕ := max (hCor b w S η sz) 1
def bdA {n : ℕ} (b w S η : ℕ) (sz : ZMod n → ℕ) (i : ZMod n) : ℕ :=
  if b ≤ sz i ∧ sz i ≤ b + η then hA b w S η sz else w + S + η
def AprimeConfig (C : ℝ) : Prop :=
  ∀ l : ℕ, 11 ≤ l →
    ∀ (n : ℕ) [NeZero n] (j b w S η : ℕ) (typ : ZMod n → Bool) (sz : ZMod n → ℕ),
      1 ≤ j → j + 1 ≤ n → (∀ i, Thick b η sz i ∨ sz i ≤ w) →
      C * ((j : ℝ) + 1) * (((w + S + η : ℕ) : ℝ) + 1) ≤ b → Clusters j (Thick b η sz) →
      ∃ (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ),
        gPar (w + S + η) S η ≤ hA b w S η sz ∧
        SizesOK (gPar (w + S + η) S η) S (hA b w S η sz) (tyA b η typ sz) ∧
        CutsOK n j (tyA b η typ sz) cuts arcLen ∧
        ThickLe2 (tyA b η typ sz) cuts arcLen ∧
        ellMax cuts arcLen ≤ 3 * j + 1 ∧
        ∀ H₁ H₂ : ZMod n → ℕ,
          (∀ i, H₁ i ≤ 2 * hA b w S η sz ∧ H₂ i ≤ 2 * hA b w S η sz) →
          (∀ i, ¬ Thick b η sz i → H₁ i ≤ 2 * (w + S + η) ∧ H₂ i ≤ 2 * (w + S + η)) →
          WordOK l (initialExponentBound l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts arcLen)
            (tyA b η typ sz) cuts arcLen
section Apply
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable [Fintype (K →ₐ[Qp] LL)]
end Apply
end Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
section CorA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
def JumpsSub (O : Type) [CommRing O] [Algebra O LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL)) : Prop :=
  ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L), CrysLat PD T₁ → CrysLat PD T₂ → F.Onto →
    ∀ (i : ZMod n) (A : Set ℤ), JumpsAtE PD T₁ emb i A → JumpsAtE PD T₂ emb i A
variable [Fintype (K →ₐ[Qp] LL)]
end CorA
section RecordA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
def JumpsSubL (LT : LocTheory) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (n : ℕ) [NeZero n]
    (emb : ZMod n → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)), JumpsSub ((LT l).PD K) ↥(OL LL) emb
end RecordA
end Formalism.MainNotions.WachCoordinates


