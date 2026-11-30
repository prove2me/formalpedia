-- Prove2me | Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:11.190278+00:00
-- url     : https://prove2.me/theorems/65ded37d-f8ed-5f44-9530-395c60628f89
-- title:
--   Residue Pi0 Eq Neg Prime
-- statement:
--   Definitions and structural lemmas for Residue Pi0 Eq Neg Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ResiduePi0EqNegPrime.lean

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_46.Thm_Formalism_MainNotions_LiftingTheory_frame_letE_idem
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def LemGPair [NeZero n] (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (b : ZMod n → ℕ)
    (S η : ℕ) (i : ZMod n) (x la : W.DD T) : Prop :=
  x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x ∧
    Formalism.MainNotions.LiftingTheory.qp W ^ b i • x = Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • la ∧
    ∃ z ∈ W.N T, Formalism.MainNotions.CrystallineLiftingInputs.DL W T i z ∧
      Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • (W.γ T la - la) =
        (W.π₀ * Formalism.MainNotions.LiftingTheory.qp W ^ (⌈aR PD.p (hpar n b S + η)⌉₊ + b i)) • z
def WachGammaDerivation [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ i : ZMod n, (i.val + d) % 2 = 1 →
    ∀ (dop : W.DD T₂ →ₗ[O] W.DD T₂), (∀ z, W.π₀ • dop z = W.γ T₂ z - z) →
    ∀ (cc : ℤ → O),
      (∀ x : ℤ, (-((PD.p : ℕ) : O)) * cc x = (((W.χΓ W.gam) ^ (-x) : Oˣ) : O) - 1) →
    ∀ x la : W.DD T₂, LemGPair W T₂ b S η i x la →
      ∃ w, Formalism.MainNotions.LiftingTheory.InNΔi W T₂ i w ∧
        aeval dop (∏ j ∈ Finset.Icc ((b i : ℤ) - ⌈aR PD.p (hpar n b S + η)⌉₊ + 1) (b i : ℤ),
          (X - C (cc j))) x = Formalism.MainNotions.LiftingTheory.qp W ^ ⌈aR PD.p (hpar n b S + η)⌉₊ • w
section Res
variable (W : LocWach PD LL O v n)
  (hAq : ∀ (i : ZMod n) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    ∃ (o : O) (g' : LetA O n), g' ∈ W.AΔ ∧
      g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g')
  (hqc : ∀ (i : ZMod n) (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0)
theorem letE_mem_AΔ (i : ZMod n) : (letE i : LetA O n) ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W i
theorem letE_idem (i : ZMod n) : (letE i : LetA O n) * letE i = letE i := Formalism.MainNotions.LiftingTheory.frame_letE_idem i
theorem letE_mul_mem {i : ZMod n} {g : LetA O n} (hg : g ∈ W.AΔ) : (letE i : LetA O n) * g ∈ W.AΔ := W.AΔ.mul_mem (letE_mem_AΔ W i) hg
include hAq in

def resq (i : ZMod n) (g : LetA O n) : O :=
  if h : g ∈ W.AΔ then
    Classical.choose (hAq i ((letE i : LetA O n) * g) (letE_mul_mem W h)
      (by rw [← mul_assoc, letE_idem]))
  else 0
end Res
section StringRepresentationDecomposition
variable (W : LocWach PD LL O v n)
end StringRepresentationDecomposition
section G56Main
variable (W : LocWach PD LL O v n)
end G56Main
end Formalism.MainNotions.N.Pv.LocalLengthBound


