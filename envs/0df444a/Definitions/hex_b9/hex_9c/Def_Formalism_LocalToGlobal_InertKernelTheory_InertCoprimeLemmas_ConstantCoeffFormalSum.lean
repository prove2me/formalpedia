-- Prove2me | Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:33:57.362728+00:00
-- url     : https://prove2.me/theorems/b99cb34e-3447-5c97-888f-7d68d52466d2
-- title:
--   Constant Coeff Formal Sum
-- statement:
--   Definitions and structural lemmas for Constant Coeff Formal Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
section Char
variable (p : ℕ) [Fact p.Prime]
theorem charZero_WW : CharZero (WW p) := by
  obtain ⟨q, hq⟩ := CharP.exists (WW p)
  rcases CharP.char_is_prime_or_zero (WW p) q with h | h
  · exfalso
    have h0 : ((q : ℕ) : WW p) = 0 := CharP.cast_eq_zero (WW p) q
    have h1 : ((q : ℕ) : kb p) = 0 := by
      have := congrArg (WittVector.constantCoeff (p := p) (R := kb p)) h0
      rw [map_natCast, map_zero] at this
      exact this
    have h2 : p ∣ q := (CharP.cast_eq_zero_iff (kb p) p q).mp h1
    have h3 : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp h2
    have h4 : ((p : ℕ) : WW p) = ((q : ℕ) : WW p) := congrArg (Nat.cast) h3
    exact WittVector.p_nonzero p (kb p) (h4.trans h0)
  · subst h
    exact CharP.charP_to_charZero (WW p)
instance charZero_K0k1 : CharZero (K0 p) :=
  haveI := charZero_WW p
  charZero_of_injective_algebraMap (IsFractionRing.injective (WW p) (K0 p))
end Char
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.K1
namespace Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
section Gen
variable {σ τ K : Type} [CommRing K]
end Gen
variable {l : ℕ} [Fact l.Prime]
section Main
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
abbrev E1 (ι : Type) : Type := ι × Fin 1 × Fin 1
def sideVariable {ι : Type} : Bool × E1 ι → MvPowerSeries (ι ⊕ ι) ℂ_[l] :=
  fun w => if w.1 then MvPowerSeries.X (Sum.inr w.2.1) else MvPowerSeries.X (Sum.inl w.2.1)
end Main
section Coord
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
variable {ι n : Type} [Fintype ι] [Fintype n]
def ext1 (f : ι → n → MaximalUnramifiedExtension l) : E1 ι → n → MaximalUnramifiedExtension l := fun e => f e.1
end Coord
section Assembly
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
end Assembly
end Formalism.L2.KerInert.K1
namespace Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
section Calc
variable {p : ℕ} [Fact p.Prime]
def sgn {σ τ : Type} (R : Type) [CommRing R] (π : σ → τ) (ε : σ → ℤ) : σ → MvPowerSeries τ R :=
  fun j => MvPowerSeries.C (ε j : R) * MvPowerSeries.X (π j)
end Calc
section Even
variable {p : ℕ} [Fact p.Prime]
end Even
section Even2
variable {p : ℕ} [Fact p.Prime]
end Even2
section Iff
variable {p : ℕ} [Fact p.Prime]
end Iff
end Formalism.L2.KerInert.K1


