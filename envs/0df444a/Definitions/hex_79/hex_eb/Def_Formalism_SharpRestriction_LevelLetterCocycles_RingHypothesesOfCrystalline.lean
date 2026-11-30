-- Prove2me | Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:13:27.25489+00:00
-- url     : https://prove2.me/theorems/79ebf3dc-dd48-5e03-a88e-5b21caa69807
-- title:
--   Ring Hypotheses Of Crystalline
-- statement:
--   Definitions and structural lemmas for Ring Hypotheses Of Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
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
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
section Letters
variable {T : LocLat G Qp LL O}
end Letters
section At0
variable (hz : PowerSeries.constantCoeff W.π₀₁ = 0)
include hz
end At0
section Avg
variable {T : LocLat G Qp LL O}
def avD (x : W.DD T) : W.DD T := ∑ δ ∈ W.DelF, W.γD T δ x
def avA (a : LetA O n) : LetA O n := ∑ δ ∈ W.DelF, W.γA δ a
end Avg
section Conv
variable {M : Type} [AddCommGroup M] [Module LL M]
end Conv
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Classical
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
structure R9 (T : LocLat G Qp LL O) : Prop where
  hz : PowerSeries.constantCoeff W.π₀₁ = 0
  πΔ : W.π₀ ∈ W.AΔ
  πsub : ∀ a ∈ W.AΔ, ∃ f : ZMod n → PowerSeries O, ∀ c, a c = PowerSeries.subst W.π₀₁ (f c)
  qq : ∃ w : (LetA O n)ˣ, W.q = (w : LetA O n) * qp W
  φπ : ∃ w : (LetA O n)ˣ, W.φA W.π₀ = (w : LetA O n) * W.π₀ * qp W ^ (PD.p - 1)
  πinj : ∀ y : W.DD T, W.π₀ • y = 0 → y = 0
  γπ : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γ T x - x = W.π₀ • x'
section Trunc
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T)
include hR9
end Trunc
section Const
variable {W} {T : LocLat G Qp LL O}
end Const
section Exp
variable {W} {T : LocLat G Qp LL O}
end Exp
section Inv
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T) {i : ZMod n} {j X σ r : ℕ}
  (hc1 : ∀ w, InI W T i w → ∃ z, IsTrunc W T i j 1 X σ w z)
  (hc4 : ∀ (a a' : O) (w w' z z' z'' : W.DD T), InI W T i w → InI W T i w' → IsTrunc W T i j 1 X σ w z →
    IsTrunc W T i j 1 X σ w' z' → IsTrunc W T i j 1 X σ (a • w + a' • w') z'' →
      ∃ p ∈ pullJ W T i j, z'' - (a • z + a' • z') = fMX W 1 X • p)
  (hc5 : ∀ w z, InI W T i w → InPN W T 1 w → IsTrunc W T i j 1 X σ w z → ∃ p ∈ pullJ W T i j, z = fMX W 1 X • p)
  {e : Fin r → W.DD T} (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) (z : Fin r → W.DD T)
  (hz : ∀ k, IsTrunc W T i j 1 X σ (e k) (z k))
include hR9 hc1 hc4 hc5 he1 hz
end Inv
section Avg2
variable {W} {T : LocLat G Qp LL O}
end Avg2
section Main
end Main
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
end


