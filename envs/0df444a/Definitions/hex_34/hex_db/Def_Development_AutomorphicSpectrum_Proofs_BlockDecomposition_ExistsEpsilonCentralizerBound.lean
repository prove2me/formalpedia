-- Prove2me | Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:53.509628+00:00
-- url     : https://prove2.me/theorems/34db9c81-bbc2-5520-9f49-c1f06c1cb36b
-- title:
--   Exists Epsilon Centralizer Bound
-- statement:
--   Definitions and structural lemmas for Exists Epsilon Centralizer Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEpsilonCentralizerBound.lean

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.TorusCh.HeightBound
section Alg
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
def Ph (h : Fin n → K[X]) (γ : Matrix (Fin n) (Fin n) K) (z : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ j, z j • (aeval γ (h j)).map (algebraMap K R)
def Qm (h : Fin n → K[X]) (γ : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin r) K)
    (N : Matrix (Fin r) (Fin n) K) (z : Fin n → R) : Matrix (Fin r) (Fin r) R :=
  N.map (algebraMap K R) * Ph h γ z * M.map (algebraMap K R)
def detPoly (h : Fin n → K[X]) (γ : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin r) K)
    (N : Matrix (Fin r) (Fin n) K) : MvPolynomial (Fin n) K :=
  (Qm h γ M N (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).det
variable {v : Fin n → K} {h : Fin n → K[X]} {γ : Matrix (Fin n) (Fin n) K}
end Alg
section Comp
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R]
variable {v : Fin n → K} {h : Fin n → K[X]} {γ e : Matrix (Fin n) (Fin n) K}
variable {M : Matrix (Fin n) (Fin r) K} {N : Matrix (Fin r) (Fin n) K}
end Comp
section Main
open scoped NumberField.AdeleRing
end Main
end GlobalTheory.CompanionTheory.TorusCh.HeightBound
end


