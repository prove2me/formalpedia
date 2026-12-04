-- Prove2me | Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:43:41.822932+00:00
-- url     : https://prove2.me/theorems/01ec2900-c5d7-5c83-838e-2e174867a2ee
-- title:
--   Unitary Matrix Of Orthonormal Local Basis All Places
-- statement:
--   Definitions and structural lemmas for Unitary Matrix Of Orthonormal Local Basis All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryMatrixOfOrthonormalLocalBasisAllPlaces.lean

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PadicPlaceBound_norm_int_le_one
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_PadicPlaceBound_norm_prime_padicComplex
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open Formalism.L2.KerInert.RepFrame (lamB lamBc LamONB)
open GlobalTheory.PadicPlaceBound (smallIdeal norm_int_le_one smallIdeal_isPrime norm_prime_padicComplex)
open scoped Pointwise
namespace GlobalTheory.KerStd.UnitaryMat
variable {D : D7} {p : ℕ} [Fact p.Prime]
def rho (D : D7) (lam : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) : D.host.E →+* ℂ_[p] :=
  lam.comp (Formalism.L2.KerInert.IntegralOrthonormalChange.embQ D τ)
section Frob
variable (lam : Qbar →+* ℂ_[p]) {σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p} (hσ : UnrOK (MaximalUnramifiedExtension p) p σ) (hc : IsResidueClassZero D p) (h0 : hP D p = 0)
include hσ hc h0
end Frob
section Entries
variable {ρ : D.host.E →+* ℂ_[p]} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {P : Matrix (Fin N) (Fin N) D.host.E}
  {P' Q' : Matrix (Fin N') (Fin N') D.host.E}
def IntIn (ρ : D.host.E →+* ℂ_[p]) (Q' : Matrix (Fin N') (Fin N') D.host.E) (P : Matrix (Fin N) (Fin N) D.host.E)
    (B : Matrix (Fin N') (Fin N) D.host.E) : Prop :=
  ∀ b a, ‖ρ ((Q' * B * P) b a)‖ ≤ 1
end Entries
section Sums
variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq κ]
end Sums
section Subst
variable {K : Type} [Field K] {κ ν ι : Type} [Fintype κ] [Fintype ν] [Fintype ι]
end Subst
section Subst2
variable {p : ℕ} [Fact p.Prime] {κ ν ι : Type} [Finite κ] [Fintype ν] [Fintype ι]
end Subst2
section Main
variable (D) {N N' r : ℕ} (lam : Qbar →+* ℂ_[p]) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E)
  (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
def yy (i : Fin r) (j : (Bool × HH D) × Fin N × Fin N') : D.host.E :=
  ∑ b', ∑ a', D.host.conj (b i b' a') * P' (tauPl D j.1) b' j.2.2 * D.host.conj (P (tauPl D j.1) a' j.2.1)
def cA (j : (Bool × HH D) × Fin N × Fin N') (k : D.what₂.Tau × Fin N' × Fin N) : ℂ_[p] :=
  if tauPl D j.1 = k.1 then
    rho D lam (tauPl D j.1) (P' (tauPl D j.1) k.2.1 j.2.2) * rho D lam (tauPl D j.1) (D.host.conj (P (tauPl D j.1) k.2.2 j.2.1))
  else 0
def cB (j : (Bool × HH D) × Fin N × Fin N') (k : D.what₂.Tau × Fin N' × Fin N) : ℂ_[p] :=
  if tauPl D j.1 = k.1 then
    rho D lam (tauPl D j.1) (D.host.conj (P' (tauPl D j.1) k.2.1 j.2.2)) * rho D lam (tauPl D j.1) (P (tauPl D j.1) k.2.2 j.2.1)
  else 0
variable {P P'}
end Main
end GlobalTheory.KerStd.UnitaryMat


