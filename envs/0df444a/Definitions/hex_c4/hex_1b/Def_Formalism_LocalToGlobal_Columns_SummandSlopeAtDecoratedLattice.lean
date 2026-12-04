-- Prove2me | Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- name    : Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:20.545562+00:00
-- url     : https://prove2.me/theorems/c41b7d34-3813-50e7-8bb3-c5f8b41d1e5d
-- title:
--   Summand Slope At Decorated Lattice
-- statement:
--   Definitions and structural lemmas for Summand Slope At Decorated Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
section Forms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def formAt {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] (b : Basis ι K V) (P : V →ₗ⋆[K] V →ₗ[K] K)
    (v : InfinitePlace K) (x y : V) : ℂ :=
  ∑ i, ∑ j, starRingEnd ℂ (v.embedding (b.repr x i)) * v.embedding (P (b i) (b j)) * v.embedding (b.repr y j)
@[reducible] def GSD.valH (S : GSD K) (d : S.D) : HLat K := ofFormB S.bV (S.Del d) fun v => S.pairAt v
@[reducible] def GSD.valNabH (S : GSD K) (d : S.D) : HLat K := ofFormB S.bV (S.Nab d) fun v => S.pairAt v
end Forms
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
abbrev oneW (lam : DomWeight n) : Unit → DomWeight n := fun _ => lam
abbrev StdV (lam : DomWeight n) : Submodule K (Pol K Unit n) := VV K (oneW lam)
def stdDelL (lam : DomWeight n) : Submodule (𝓞 K) (StdV K lam) :=
  (delStd K (oneW lam)).comap ((StdV K lam).subtype.restrictScalars (𝓞 K))
def stdNabL (lam : DomWeight n) : Submodule (𝓞 K) (StdV K lam) :=
  (nabStd K (oneW lam)).comap ((StdV K lam).subtype.restrictScalars (𝓞 K))
def stdPair (lam : DomWeight n) : StdV K lam →ₗ⋆[K] StdV K lam →ₗ[K] K := pairK (oneW lam) fun _ => 1
@[reducible] def stdDelH (lam : DomWeight n) : HLat K :=
  ofFormB (bVV K (oneW lam)) (stdDelL K lam) (formAt (bVV K (oneW lam)) (stdPair K lam))
@[reducible] def stdNabH (lam : DomWeight n) : HLat K :=
  ofFormB (bVV K (oneW lam)) (stdNabL K lam) (formAt (bVV K (oneW lam)) (stdPair K lam))
end Std
def kap (R : Ranks) : ℕ := R.N 0 - 1
theorem kap_succ (R : Ranks) : kap R + 1 = R.N 0 := by
  have h : R.N 0 = R.k := by simp [Ranks.N]
  have := R.m_add_three_le_k
  unfold kap
  omega
def castW {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : Fin (κ + 1) → ℤ := fun i => lam.w (Fin.cast h i)
section Nums
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
def lamZ (u : Pr.Word) (τ : X.Tau) : Fin (kap R + 1) → ℤ := castW (kap_succ R) (W.lamTrue u 0 τ)
variable (Pr) in

def logTC (u : Pr.Word) : ℝ := Real.log (Pr.T u)
variable (Pr) in

def loggC : ℝ := Real.log ((Pr.g 0 : ℝ) * (Pr.g 1 : ℝ))
variable (X) in

def vC : ℝ := |(NumberField.discr X.E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ X.E : ℝ)) / 2
variable (Pr R) in

def NumbersC (u : Pr.Word) (C₀ a b' L eta S : ℝ) : Prop :=
  Numbers C₀ a b' L (vC X) (logTC Pr u) (loggC Pr) eta S R.k R.m R.t (R.N R.m)
structure WtWin (u : Pr.Word) (C₀ a b' S : ℝ) : Prop where
  top : ∀ τ ∈ W.tops, a ≤ (W.aTop u τ : ℝ) ∧ (W.aTop u τ : ℝ) ≤ 2 * a ∧ b' ≤ (W.bTop u τ : ℝ) ∧ (W.bTop u τ : ℝ) ≤ 2 * b'
  top_wt : ∀ τ ∈ W.tops, (wt (lamZ W u τ) : ℝ) ≤ W.aTop u τ + (R.k : ℝ) * S
  top_plus : ∀ τ ∈ W.tops, (wt (plus (lamZ W u τ)) : ℝ) ≤ W.aTop u τ + (R.k : ℝ) * (W.bTop u τ + S)
  oth_plus : ∀ τ, τ ∉ W.tops → (wt (plus (lamZ W u τ)) : ℝ) ≤ ((R.k : ℝ) + 3) * S
  oth_wt : ∀ τ, τ ∉ W.tops → (wt (lamZ W u τ) : ℝ) ≤ C₀ * (R.k : ℝ) * S
  oth_last : ∀ τ, τ ∉ W.tops → |(W.bTop u τ : ℝ)| ≤ C₀ * S
def ZiiC (u : Pr.Word) (C a b' L S : ℝ) : ℝ :=
  -(∑ τ ∈ W.tops, (W.aTop u τ : ℝ) / (R.k : ℝ) * logTC Pr u) - C * W.tops.card * a * Real.log (R.k : ℝ)
    - C * X.f * (R.k : ℝ) * (b' + S) * Real.log (R.k : ℝ) - C * X.f * S * logTC Pr u - C * X.f * (R.k : ℝ) ^ 2 * L
def ZiiiC (u : Pr.Word) (C a b' L S : ℝ) : ℝ :=
  C * W.tops.card * a * Real.log ((R.k : ℝ) * vC X)
    + C * X.f * (b' + S) * ((R.k : ℝ) * Real.log ((R.k : ℝ) * vC X) + logTC Pr u) + C * X.f * (R.k : ℝ) ^ 2 * L
end Nums
section Named
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def GSD.OrthMean (S : GSD K) (h : S.Ok) : Prop :=
  (S.toH h S.intDel).mu = @mean S.Cl h.fintypeCl fun c => (S.valH (S.outSec.rep c)).mu
def GSD.OrthMax (S : GSD K) (h : S.Ok) : Prop :=
  ∃ c : S.Cl, (S.toH h S.intDel).muMax ≤ (S.valH (S.outSec.rep c)).muMax
variable (K) {n : ℕ}
def DualSlope (lam : DomWeight n) : Prop := (stdDelH K lam).mu = -(stdNabH K lam).mu
def SlopeLeMax (lam : DomWeight n) : Prop := (stdNabH K lam).mu ≤ (stdNabH K lam).muMax
def MaxSlopeNablaBound {κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : Prop := (stdNabH K lam).muMax ≤ MeanSquareWeightBound (castW h lam)
end Named
def MaxSlopeNablaSharpBound (K : Type) [Field K] [NumberField K] [StarRing K] {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : Prop :=
  (stdNabH K lam).muMax ≤ (wt (plus (castW h lam)) : ℝ) * Real.log ((κ : ℝ) + 1)
    + ((κ : ℝ) + 1) * (κ : ℝ) / 2 * Real.log ((plus (castW h lam) 0 : ℝ) + (κ : ℝ) + 1)
def StdWeylSlopes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (n κ : ℕ) (h : κ + 1 = n) (lam : DomWeight n),
    DualSlope K lam ∧ MaxSlopeNablaSharpBound K h lam
section NamedCol
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def SummandSlopeAtDecoratedLattice (u : Pr.Word) : Prop :=
  ∀ d : (colGSD W Ch u 0).D, ((colGSD W Ch u 0).valH d).mu =
    -(∑ τ, (wt (lamZ W u τ) : ℝ) / (R.k : ℝ) * logTC Pr u) + ∑ τ, (stdDelH X.K (W.lamTrue u 0 τ)).mu
def MaxSlopeSummandWithConstant (u : Pr.Word) (C₅ : ℝ) : Prop :=
  ∀ d : (colGSD W Ch u 0).D, ((colGSD W Ch u 0).valH d).muMax ≤
    ∑ τ, ((wt (plus (lamZ W u τ)) : ℝ) * (C₅ * Real.log ((R.k : ℝ) * vC X))
      + (R.k : ℝ) ^ 2 * Real.log ((plus (lamZ W u τ) 0 : ℝ) + (R.k : ℝ)) + |(W.bTop u τ : ℝ)| * logTC Pr u)
def MaxSlopeSummandExplicitForm (u : Pr.Word) : Prop :=
  ∀ d : (colGSD W Ch u 0).D, ((colGSD W Ch u 0).valH d).muMax ≤
    ∑ τ, ((wt (plus (lamZ W u τ)) : ℝ) * Real.log (4 * (R.k : ℝ) ^ 4 * vC X ^ 2)
      + (R.k : ℝ) * ((R.k : ℝ) - 1) / 2 * Real.log ((plus (lamZ W u τ) 0 : ℝ) + (R.k : ℝ))
      - (lamZ W u τ (Fin.last (kap R)) : ℝ) * logTC Pr u)
end NamedCol
def SummandSlopeAllData : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m), X.Ok → Pr.Ok →
    2 * X.f * R.k < Pr.g 0 - 1 → ∀ u, SummandSlopeAtDecoratedLattice W Ch u
def MaxSlopeSummandAllData : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m), X.Ok → Pr.Ok →
    2 * X.f * R.k < Pr.g 0 - 1 → 2 ≤ vC X → ∀ u, MaxSlopeSummandExplicitForm W Ch u
section Main
end Main
section PartI
def logOp {K : Type} [Field K] [NumberField K] [StarRing K] (A B : HLat K) (φ : A.V →ₗ[K] B.V) (v : InfinitePlace K) : ℝ :=
  Real.log (Formalism.HN.opNormAt A.b A.X B.b B.X v φ ^ 2)
theorem brz_N_succ (R : Ranks) (j : ℕ) : R.N j - 1 + 1 = R.N j := by
  have h1 : R.k ≤ R.N j := Nat.le_add_right _ _
  have := R.m_add_three_le_k
  omega
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
abbrev StepArg (u : Pr.Word) : Type := ∀ j : ℕ, ColV W Ch u j →ₗ[X.K] ColV W Ch u (j + 1)
variable {W Ch} in

def chainArg {u : Pr.Word} (kk : StepArg W Ch u) : ∀ j : ℕ, ColV W Ch u 0 →ₗ[X.K] ColV W Ch u j
  | 0 => LinearMap.id
  | j + 1 => kk j ∘ₗ chainArg kk j
def nuZ (u : Pr.Word) (j : ℕ) (τ : X.Tau) : Fin (R.N j - 1 + 1) → ℕ :=
  fun i => (castW (brz_N_succ R j) (W.nuW u (j + 1) τ) i).toNat
def wZ (u : Pr.Word) (j : ℕ) (τ : X.Tau) : ℕ := ⌊wG R ((RowPar.of (W.hc u τ)).eAt j) (j + 1)⌋.toNat
def lamMZ (u : Pr.Word) (τ : X.Tau) : Fin (R.N R.m - 1 + 1) → ℤ := castW (brz_N_succ R R.m) (W.lamTrue u R.m τ)
def sgZ (τ : X.Tau) : Fin (R.N R.m - 1) → ℤ := (W.sgTrue τ).w
structure WtWinI (u : Pr.Word) (T2 : Finset X.Tau) (C₀ a b' L eta S : ℝ) : Prop where
  disj : Disjoint W.tops T2
  nu_anti : ∀ (j : Fin R.m) τ, Antitone (nuZ W u j τ)
  top : ∀ τ ∈ W.tops, a ≤ ((W.aTop u τ).toNat : ℝ) ∧ ((W.aTop u τ).toNat : ℝ) ≤ 2 * a ∧ (W.bTop u τ : ℝ) ≤ 2 * b'
  nu_top : ∀ j : Fin R.m, ∀ τ ∈ W.tops, nuZ W u j τ 0 = (W.aTop u τ).toNat + wZ W u j τ ∧ (wZ W u j τ : ℝ) ≤ 2 * b' ∧
    ∀ i, i ≠ 0 → (nuZ W u j τ i : ℝ) ≤ (2 + C₀) * b'
  nu_thin : ∀ (j : Fin R.m) τ, τ ∉ W.tops → τ ∉ T2 → ∀ i, (nuZ W u j τ i : ℝ) ≤ (2 + C₀) * b'
  inter : ∀ τ, Formalism.LogVandermondeBounds.flipTwoThree.Interlace (lamMZ W u τ) (sgZ W τ)
  logW : ∀ τ, Real.log (Wnum (lamMZ W u τ) : ℝ) ≤ C₀ * L
  topWeightBound : ∀ τ ∈ W.tops, (Formalism.LogVandermondeBounds.flipTwoThree.B0 (lamMZ W u τ) (sgZ W τ) : ℝ) ≤ W.bTop u τ + eta + S
  otherWeightBound : ∀ τ, τ ∉ W.tops → (Formalism.LogVandermondeBounds.flipTwoThree.B0 (lamMZ W u τ) (sgZ W τ) : ℝ) ≤ eta + S
  slots : ∀ τ, ∃ Y : Finset (Fin (R.N R.m - 1)), Y.card ≤ 3 ∧ ((∑ i ∈ Yᶜ, Formalism.LogVandermondeBounds.flipTwoThree.len (lamMZ W u τ) i : ℤ) : ℝ) ≤ eta + S
  deg_top : ∀ τ ∈ W.tops, ((W.aTop u τ).toNat : ℝ) - W.bTop u τ - C₀ * (S + eta + (R.m : ℝ) * R.t) ≤ (W.degTrue u τ : ℝ)
  deg_oth : ∀ τ, τ ∉ W.tops → -(S + eta) - C₀ * ((R.m : ℝ) * R.t) ≤ (W.degTrue u τ : ℝ)
variable (hX : X.Ok)
structure SizeIn (u : Pr.Word) (kk : StepArg W Ch u) (B : HLat X.K) (Pt : ColV W Ch u R.m →ₗ[X.K] B.V)
    (C₀ L logOm : ℝ) (logOms : X.Tau → InfinitePlace X.K → ℝ) (logTh : Fin R.m → InfinitePlace X.K → ℝ) : Prop where
  per : ∀ τ, mean (logOms τ) = logOm
  per_le : |logOm| ≤ C₀ * L
  th : ∀ j, mean (logTh j) ≤ C₀ * Fintype.card X.Tau * (((R.N R.m - 1 : ℕ) : ℝ) + 1) ^ 2 * L
  z1 : ∀ (j : Fin R.m) v, logOp (latH W Ch hX u j) (latH W Ch hX u (j + 1)) (kk j) v ≤
    ∑ τ, placeTerm (nuZ W u j τ) (logOms τ v) + logTh j v
      + C₀ * Fintype.card X.Tau * (R.m : ℝ) ^ 2 * (((R.N R.m - 1 : ℕ) : ℝ) + 1) ^ 2 * (L + logTC Pr u + loggC Pr)
  z3 : ∀ v, logOp (latH W Ch hX u R.m) B Pt v ≤ ∑ τ, MeanSquareTwistBound (lamMZ W u τ) (sgZ W τ) (logTC Pr u)
  submul : Pt ∘ₗ chainArg kk R.m ≠ 0 → ∀ v, logOp (Mu0H W Ch hX u) B (Pt ∘ₗ chainArg kk R.m) v ≤
    logOp (latH W Ch hX u R.m) B Pt v + ∑ j : Fin R.m, logOp (latH W Ch hX u j) (latH W Ch hX u (j + 1)) (kk j) v
end PartI
end Formalism.L2.Col


