-- Prove2me | Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:08:22.047525+00:00
-- url     : https://prove2.me/theorems/41e51f4e-29bb-4c75-b08a-f70dd695860a
-- title:
--   Functional Lower Bound Of Conditions Numeric
-- statement:
--   Definitions and structural lemmas for Functional Lower Bound Of Conditions Numeric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
namespace Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
structure FunData (K : Type) [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} (Df : DefSide Bs) where

  n : ℕ

  X' : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ

  M : Submodule (𝓞 K) (Fin n → K)

  vmu : ∀ t : Bs.Tup, Matrix (Fin n) (Fin (Df.nV t)) K

  Tf : Finset (Pl K)

  dF : Pl K → ℤ

  m : ℕ

  rq : Bs.Tup → Fin m × Fin m → K

  dl : Pl K → ℝ

  Sd : Finset ℕ

  Se : Finset ℕ

  N0 : Fin m × Fin m → ℤ → ℕ → ℝ

  zA : Fin m × Fin m → K

  zA' : Fin m × Fin m → K

  zT : Fin m × Fin m → ℤ → K

  zTd : Fin m × Fin m → Bool → ℤ → K

  gT : Fin m × Fin m → ℤ → Pl K → ℤ

  ch : Pl K → Bool

  dd : Fin m × Fin m → ℕ

  hd : Fin m × Fin m → ℕ

  yy : Fin m × Fin m → ℕ

  Sq : Type

  S0 : Finset Sq

  sv0 : Sq

  cc : Sq → ℕ

  qq : Sq → ℕ

  f : ℕ

  k : ℕ

  tt : ℕ

  cl : ℕ → ℕ → ℤ

  g1 : ℕ

  g2 : ℕ

  pd : ℕ

  pd' : ℕ

  dE : ℤ

  Bw : ℝ
namespace FunData
variable {Bs : DefBase K} {Df : DefSide Bs} (O : FunData K Df)
def r : ℝ := (O.k : ℝ) + O.m - 1
def nr : ℕ := O.k + O.m
def s : ℕ := O.k + O.m + 5
def N : ℕ := O.k + O.m * (O.tt + O.s + 1)
def np : ℝ := (O.r + 1) + O.m * (O.r + 5)
def Lc : ℕ := (Finset.range O.f).sup fun τ => (O.cl τ 2 - O.cl τ O.k).toNat
def ga (C : ℝ) : ℕ :=
  max (max ⌈C * (O.N : ℝ) ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ)⌉₊
    (2 * O.N ^ 3 + 2 * O.s + 3)) ⌈48 * (O.nr : ℝ) ^ 2 * Real.sqrt (O.m : ℝ)⌉₊
def Rp (C : ℝ) : ℝ := ((O.m : ℝ) + 1) * ((O.ga C : ℝ) + 1) + O.Lc + O.np
def EMM (C : ℝ) : ℝ := 4 * (O.f : ℝ) * O.np * O.Rp C * Real.log (O.np * O.Rp C)
def PPF (C b : ℝ) : ℝ :=
  C * (O.f : ℝ) ^ 2 * (O.nr : ℝ) ^ 6 *
    Real.log (b * O.nr * O.g1 * O.g2 * O.pd * O.pd' * |(O.dE : ℝ)|)
open Classical in

def ee (C b : ℝ) (q : O.Sq) : ℕ :=
  if q = O.sv0 then ⌊O.PPF C b / Real.log (O.qq O.sv0)⌋₊ + 1 else 2
def Sig0 (C b : ℝ) : ℝ := ∑ q ∈ O.S0, (O.ee C b q : ℝ) * Real.log (O.qq q)
def cS : ℝ := ∑ q ∈ O.S0, (O.cc q : ℝ) * Real.log (O.qq q)
def bFP (C b : ℝ) : ℝ :=
  C * O.f * b * O.N * O.m * (O.m * Real.log b + O.m * O.Sig0 C b) +
    C * O.f * (O.m : ℝ) ^ 2 * (O.N : ℝ) ^ 2 * (Real.log b + O.Sig0 C b) * b
def bIPa (C b : ℝ) : ℝ := C * O.f * O.m * O.N * b * Real.log b + C * (O.m : ℝ) ^ 2 * (O.N : ℝ) ^ 2 * O.Sig0 C b
def bIP (C b : ℝ) : ℝ := O.bIPa C b + 3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * Real.log b
def bDel (C b : ℝ) : ℝ :=
  C * O.f * (2 * (O.N : ℝ)) * Real.log ((O.f : ℝ) * (2 * (O.N : ℝ))) + C * O.f * (2 * (O.N : ℝ)) * O.Bw * Real.log b +
    C * O.f * (2 * (O.N : ℝ)) ^ 2 * O.Bw * O.cS
def bArch (C b : ℝ) : ℝ :=
  C * O.f * (2 * (O.N : ℝ)) * O.Bw * (Real.log b + Real.log (O.Bw * (2 * (O.N : ℝ)))) +
    C * O.f * (O.N : ℝ) ^ 2 * (Real.log b + Real.log ((O.f : ℝ) * (2 * (O.N : ℝ)) * O.Bw)) + C * (O.N : ℝ) ^ 2 * O.cS
def bTH (C x b : ℝ) : ℝ := C * O.f * b * (Real.log b + Real.log x)
def pol (C b : ℝ) : ℝ :=
  100000 * C ^ 3 * O.f * (O.m : ℝ) ^ 2 * (O.N : ℝ) ^ 2 * (O.r * O.N * Real.log b + O.PPF C b)
end FunData
section Leaves
variable {Bs : DefBase K} {Df : DefSide Bs}
def LeafMM (O : FunData K Df) (C : ℝ) : Prop :=
  O.M.FG ∧ O.M ≠ ⊥ ∧ (∀ v, IsUnit (O.X' v).det) ∧ muMaxDef (Pi.basisFun K (Fin O.n)) O.X' O.M ≤ O.EMM C
def LeafC (S : IndefData Df) (O : FunData K Df) : Prop :=
  ∃ Ψ : Matrix (Fin O.n) (Fin S.D) K, ∀ t, (t = Bs.μ0 ∨ ∃ w, S.μ w = t) →
    Ψ * S.ι t * Df.Pq t = (∏ ij, O.rq t ij)⁻¹ • O.vmu t
def LeafKer (O : FunData K Df) : Prop :=
  LinearMap.ker (O.vmu Bs.μ0).mulVecLin = Df.U Bs.μ0
def LeafFP (O : FunData K Df) (μ : Pl K → Bs.Tup) (C b : ℝ) : Prop :=
  (∀ w : Pl K, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat (O.vmu (μ w)) (Df.Mt (μ w))) ≤
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-(O.dF w)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) O.M)) ∧
    (∀ w : Pl K, w ∉ O.Tf → O.dF w = 0) ∧ 2 * ∑ w ∈ O.Tf, lw w * (O.dF w : ℝ) ≤ O.bFP C b
def LeafIP (S : IndefData Df) (O : FunData K Df) (C b : ℝ) : Prop :=
  (∀ vb : Matrix (Fin O.n) (Fin (Df.dQ Bs.μ0)) K, vb * Df.Pq Bs.μ0 = O.vmu Bs.μ0 →
      htMap (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (Df.XQ Bs.μ0) (Pi.basisFun K (Fin O.n)) O.X'
        (Matrix.mulVecLin vb) ≤ O.bIPa C b) ∧
    ∃ g : InfinitePlace K → ℝ, (∀ v p, Df.Qp Bs.μ0 p ≠ ⊥ → g v ≤ ∑ j, Real.log (S.lam j Bs.μ0 p v)) ∧
      -(3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * Real.log b) ≤ meanInf K g
def LeafOneSquare (O : FunData K Df) (μ : Pl K → Bs.Tup) (C b : ℝ) : Prop :=
  (∀ ij, O.rq Bs.μ0 ij = 1) ∧ (∀ w ij, O.rq (μ w) ij ≠ 0) ∧ (∀ l ∈ O.Se, l.Prime) ∧
    (∀ ij, O.dd ij = 2 * O.hd ij) ∧ (∀ ij, O.dd ij ≤ 2 * O.N) ∧ (∀ ij, O.yy ij + 1 ≤ O.m) ∧
    (∀ q ∈ O.S0, O.cc q ≤ O.ee C b q) ∧
    ∀ w : Pl K, ∀ ij, (vw w (O.rq (μ w) ij) : ℝ) ≤ |(vw w (O.zA ij) : ℝ)| + |(vw w (O.zA' ij) : ℝ)| +
      4 * (∑ s ∈ Icc (1 : ℤ) (O.hd ij), (|((vw w (O.zT ij s) + O.gT ij s w : ℤ) : ℝ)| +
        |((vw w (O.zTd ij (O.ch w) s) + O.gT ij s w : ℤ) : ℝ)|)) +
      5 * (∑ s ∈ Icc (1 : ℤ) (O.hd ij), wt O.Sd (O.N0 ij s) w) +
      O.dd ij * wt O.Se (fun l => 1 / (l : ℝ) ^ 2) w + 6 * O.dl w +
      O.yy ij * (2 * ∑ q ∈ O.S0, (O.cc q : ℝ) * (vw w (O.qq q : K) : ℝ))
def PrimeCountingSumBound (O : FunData K Df) (C x b : ℝ) : Prop :=
  (∀ l ∈ O.Sd, l.Prime) ∧ ∀ ij, ∀ s : ℤ, 1 ≤ s → s ≤ O.hd ij →
    (∀ l ∈ O.Sd, 0 ≤ O.N0 ij s l) ∧ ∑ l ∈ O.Sd, O.N0 ij s l * Real.log l ≤ O.bTH C x b
def LeafINT (O : FunData K Df) (C b : ℝ) : Prop :=
  (∀ w, 0 ≤ O.dl w) ∧ (∀ F : Finset (Pl K), ∑ w ∈ F, lw w * O.dl w ≤ O.bDel C b) ∧
    ∀ ij, O.zA ij ≠ 0 ∧ O.zA' ij ≠ 0 ∧
      ∀ w, -(3 * O.dl w) ≤ (vw w (O.zA ij) : ℝ) ∧ -(3 * O.dl w) ≤ (vw w (O.zA' ij) : ℝ)
def LeafARCH (O : FunData K Df) (C b : ℝ) : Prop :=
  ∀ ij, meanInf K (fun v => Real.posLog ‖v.embedding (O.zA ij)‖) ≤ O.bArch C b ∧
    meanInf K (fun v => Real.posLog ‖v.embedding (O.zA' ij)‖) ≤ O.bArch C b
def LeafTHB (O : FunData K Df) (C x b : ℝ) : Prop :=
  (∀ ij, ∀ s : ℤ, 1 ≤ s → s ≤ O.hd ij → O.zT ij s ≠ 0 ∧ ∀ c, O.zTd ij c s ≠ 0) ∧
    (∀ ij s, HtLe (O.gT ij s) (O.zT ij s) (O.bTH C x b)) ∧ ∀ ij c s, HtLe (O.gT ij s) (O.zTd ij c s) (O.bTH C x b)
def leafHypothesesConst (O : FunData K Df) : Prop :=
  2 ≤ O.m ∧ O.m + 3 ≤ O.k ∧ O.m ^ 4 ≤ O.f ∧ O.f ≤ O.k
def LatticeConstantBound (O : FunData K Df) (b : ℝ) : Prop := (O.Lc : ℝ) ≤ b
def DegreeAndSizeBounds (O : FunData K Df) (C b : ℝ) : Prop :=
  (O.m : ℝ) * O.f * (O.N : ℝ) ^ 2 ≤ b ∧ 80 * O.r ^ 4 ≤ O.N ∧ O.np ≤ 2 * O.m * O.r ∧
    O.Rp C ≤ C * O.m * (O.N : ℝ) ^ 3 * b ∧ Real.log (O.np * O.Rp C) ≤ 4 * Real.log b
def PrimePowerModuliSumBound (O : FunData K Df) (C b : ℝ) : Prop :=
  (∀ q ∈ O.S0, IsPrimePow (O.qq q)) ∧ O.Sig0 C b ≤ 2 * O.PPF C b
def LeafCS (O : FunData K Df) (b : ℝ) : Prop := O.cS ≤ 45 * O.f * Real.log b
def LeafWt (O : FunData K Df) (C b : ℝ) : Prop :=
  1 ≤ O.Bw ∧ O.Bw ≤ C * b ∧ Real.log O.Bw ≤ C * Real.log b
def LeafPol (O : FunData K Df) (C x CH b : ℝ) : Prop := O.pol C b ≤ x ^ CH
end Leaves
section Sizes
variable {Bs : DefBase K} {Df : DefSide Bs}
end Sizes
section Hence
open PI.LocGlobInclWork
end Hence
section IPFirst
variable {Bs : DefBase K} {Df : DefSide Bs}
end IPFirst
section Main
variable {Bs : DefBase K} {Df : DefSide Bs}
end Main
end Formalism.L2.Indef.Tree


