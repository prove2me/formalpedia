-- Prove2me | Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:52:55.418048+00:00
-- url     : https://prove2.me/theorems/b81c9007-6bcb-5db0-9a14-10c52b36cfde
-- title:
--   Theorem BConstants
-- statement:
--   Definitions and structural lemmas for Theorem BConstants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
section PieceA1
def LitFormalDegree : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool), ∃ c : ℝ, 0 < c ∧
    ∀ (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H), IsHCParam lam → IsDS ε lam σ → v ≠ 0 →
      fdegOf (Formalism.REAL.muG ε) σ v = c * fdegHC lam
end PieceA1
section PieceA2
def OrbDat {k r : ℕ} (L : LocBessel k r) : Type :=
  {x : Point ℂ (r + 1) × Mx k r × Measure (Mt k r) × Measure (PairSp k r) //
    Gpt (Tz k r L.z) (Tz k r L.z') x.1 ≠ 0 ∧ IsPtRep L x.1 x.2.1 ∧ IsRelStab L x.2.1 ∧
      IsRootMeas L x.1 x.2.1 x.2.2.1 ∧ IsOrbQuot L x.2.1 x.2.2.1 x.2.2.2}
def OneStepCellExpansion (D : D7) (Ch Cg Cq Cb : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (Hν : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → Type) [∀ ν, NormedAddCommGroup (Hν ν)]
    [∀ ν, InnerProductSpace ℂ (Hν ν)] [∀ ν, CompleteSpace (Hν ν)]
    (σν : ∀ ν, Mx D.R.k D.R.rS → (Hν ν →L[ℂ] Hν ν)) (fν : ∀ _ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)),
    (κ = 1 ∨ κ = ka) → LocOk0 D Ch Cg L lam0 ka b κ → BesselRangeNearParameter D Cg Cq L lam0 p →
    IsSection D.R.k D.R.rS L.z L.z' μsec →
    (∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
      IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) (σν ν) ∧ IsKFinCoefH (σν ν) (fν ν) ∧
      (jNorm2 L (fν ν) μsec = 1 ∨
        ((∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q → L.J (fν ν) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0) ∧
          ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH (σν ν) f' →
            ∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0))) →
    ∀ (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℤ) (l : Fin (D.R.rS + 1)) (sg : Bool),
      ∑ s, |(μ s : ℝ)| + ((l : ℕ) + 1 : ℕ) ≤ ((D.R.rS + 1) * p : ℕ) →
      ∃ a : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) →₀ ℂ,
        (∀ ν ∈ a.support, ∑ s, |(ν s : ℝ)| ≤ ((l : ℕ) + 1 : ℕ)) ∧
        (a.sum fun _ c => ‖c‖) ≤ b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) ∧
        (∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q →
          (if sg then Dbig ((l : ℕ) + 1) q else star (Dbig ((l : ℕ) + 1) q)) •
              L.J (fν μ) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) =
            a.sum fun ν c => c • L.J (fν (μ + ν)) (bigCell D.R.k D.R.rS q.1 (μsec q.2))) ∧
        (LocOk D Ch Cg L lam0 ka b κ →
          ((D.R.rS + 1 : ℕ) : ℝ) * (l1 L.lam lam0 + (((D.R.rS + 1) * p : ℕ) : ℝ)) ≤
            hNC L.ε lam0 / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ)) →
        ∀ x : OrbDat L,
          (if sg then Dpt x.1.1 l else star (Dpt x.1.1 l)) • OrbInt L (fν μ) x.1.2.1 x.1.2.2.2 =
            a.sum fun ν c => c • OrbInt L (fν (μ + ν)) x.1.2.1 x.1.2.2.2)
end PieceA2
section PieceA3
def PieriShellBound (D : D7) (Ch Cg Cq C1 CA CQ : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS) (w : L.Hs) (j : ℕ),
    CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j →
    l1 L.lam lam0 + 1 ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
    (j : ℝ) + 2 ≤ bv / (C1 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2) →
    ∃ (X : Fin (2 * D.R.rS + D.R.k + 1) → Mx D.R.k D.R.rS → ℝ) (ιs : Type) (_ : Fintype ιs)
      (sI : ιs → Fin (2 * D.R.rS + D.R.k + 1)) (A : ιs → ℝ) (Ls : ιs → LocBessel D.R.k D.R.rS)
      (Bs : ∀ s, (Ls s).Hs → (Ls s).Wp) (Ps : ιs → Mx D.R.k D.R.rS)
      (ws : ∀ (_c : Fin (2 * D.R.rS + D.R.k + 1)) (s : ιs), (Ls s).Hs),
      Fintype.card ιs ≤ 2 * D.R.rS + D.R.k + 1 ∧
      (∀ c g, 0 ≤ X c g) ∧ (∀ g ∈ UH (Hpk D.R.k D.R.rS), la D L 0 g ^ 2 = ∑ c, X c g) ∧
      (∀ s, 0 ≤ A s ∧ A s ≤ Tz D.R.k D.R.rS L.z * ka ^ (2 * D.R.rS) * b ^ CA) ∧
      (∀ s, (Ls s).lam = L.lam - Pi.single (sI s) 1 ∧ (Ls s).u = L.u ∧ (Ls s).z = L.z ∧
        ShellCommonHypotheses D Ch Cg (Ls s) lam0 ka b bv (Bs s) μG μS νq (Ps s)) ∧
      (∀ c s, ws c s ∈ shell (Ls s) (Ps s) (j + 2)) ∧
      (∀ c, ∀ g ∈ UH (Hpk D.R.k D.R.rS), X c g * ‖Bf (L.σ g w)‖ ^ 2 ≤
        (Fintype.card ιs : ℝ) * ∑ s, A s * ‖Bs s ((Ls s).σ g (ws c s))‖ ^ 2) ∧
      ∀ c, ∑ s, ‖ws c s‖ ^ 2 ≤
        (CQ * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * b) ^ (2 * (2 * D.R.rS + 2) + 1) * ‖w‖ ^ 2
end PieceA3
section PieceA4
open Formalism.HermitianLatticeCounting.ExpansionTerms
section Geo
variable {k r : ℕ}
end Geo
def DerivedActionPhaseBound (D : D7) (Ch Cg Cq Cs : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (Bf : L.Hs → L.Wp)
    (μG μS νq : Measure (Mt D.R.k D.R.rS)) (P : Mx D.R.k D.R.rS),
    ShellCommonHypotheses D Ch Cg L lam0 ka b bv Bf μG μS νq P →
    l1 L.lam lam0 ≤ q0 Cq (2 * D.R.rS + 2) L.ε L.u lam0 →
    ∃ Eop : Fin (2 * D.R.rS + D.R.k + 1) × Fin (2 * D.R.rS + D.R.k + 1) → L.Hs → L.Hs,
      (∀ i j w, w ∈ shell L P j → Eop i w ∈ shell L P (j + 2)) ∧
      (∀ (j : ℕ) w, w ∈ shell L P j →
        ∑ i, ‖Eop i w‖ ^ 2 ≤ (Cs * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 * (b + j)) ^ 2 * ‖w‖ ^ 2) ∧
      ∀ (Y : Mx D.R.k D.R.rS) (θ : ℝ), Y * Y * Y = 0 →
        (∀ t : ℝ, (1 + (t : ℂ) • Y + ((t : ℂ) ^ 2 / 2) • (Y * Y)) ∈ Nset D.R.k D.R.rS ∧
          psi D.R.k D.R.rS L.z L.c (1 + (t : ℂ) • Y + ((t : ℂ) ^ 2 / 2) • (Y * Y)) =
            Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)) →
        ∀ (j : ℕ) w, w ∈ shell L P j → ∀ g ∈ UH (Hpk D.R.k D.R.rS),
          ((θ : ℂ) * Complex.I) • Bf (L.σ g w) = ∑ i, (g⁻¹ * Y * g) i.1 i.2 • Bf (L.σ g (Eop i w))
end PieceA4
section PieceB1
def BpAll (D : D7) (Ch Cg Cb : ℝ)
    (Near : (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → Prop) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (ka b : ℝ), LocOk D Ch Cg L lam0 ka b 1 → Near L.lam lam0 →
    IsKFinCoefH L.σ f → IsSection D.R.k D.R.rS L.z L.z' μsec →
    ∀ γ : Point ℂ (D.R.rS + 1), Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0 → BpIneq D Cb L f μsec b γ
def FrC (D : D7) (Cf ka : ℝ) : ℝ :=
  max ka⁻¹ (ka⁻¹)⁻¹ ^ (Cf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) *
    max (ka ^ D.R.rS) (ka ^ D.R.rS)⁻¹ ^ (Cf * ((2 * D.R.rS + 2 : ℕ) : ℝ))
def GsC (D : D7) (ka : ℝ) : ℝ := ka⁻¹ ^ (2 * D.R.rS * (D.R.rS + 1)) * (ka ^ D.R.rS) ^ (4 * (D.R.rS + 1))
def GapFr (D : D7) (Cgf : ℝ) (ε : Fin (2 * D.R.rS + D.R.k + 1) → Bool) (lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) : Prop :=
  GapAtLeast ε lam (Cgf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3))
end PieceB1
section PieceB2
section HS
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end HS
section Loc
variable {k r : ℕ}
def withRep (L : LocBessel k r) (lam' : Fin (2 * r + k + 1) → ℝ) (hlam' : IsHCParam lam') (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ' : Mx k r → (H →L[ℂ] H))
    (hσ' : IsDSHpk k r L.ε lam' σ') : LocBessel k r where
  ε := L.ε
  lam := lam'
  hlam := hlam'
  z := L.z
  z' := L.z'
  hz := L.hz
  hz' := L.hz'
  u := L.u
  u' := L.u'
  Hs := H
  σ := σ'
  hσ := hσ'
  Wp := L.Wp
  π := L.π
  hπ := L.hπ
  Wq := L.Wq
  π' := L.π'
  hπ' := L.hπ'
  c := L.c
  μW := L.μW
  μW' := L.μW'
  hμW := L.hμW
  hμW' := L.hμW'
  κN := L.κN
end Loc
def ExFamC (D : D7) (Ch Cg Cq : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (f0 : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)),
    (κ = 1 ∨ κ = ka) → LocOk0 D Ch Cg L lam0 ka b κ → BesselRangeNearParameter D Cg Cq L lam0 p →
    IsSection D.R.k D.R.rS L.z L.z' μsec → IsKFinCoefH L.σ f0 → jNorm2 L f0 μsec = 1 →
    ∃ (Hν : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → Type) (_ : ∀ ν, NormedAddCommGroup (Hν ν))
      (_ : ∀ ν, InnerProductSpace ℂ (Hν ν)) (_ : ∀ ν, CompleteSpace (Hν ν))
      (σν : ∀ ν, Mx D.R.k D.R.rS → (Hν ν →L[ℂ] Hν ν)) (fν : ∀ _ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
        Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)), fν 0 = f0 ∧
      ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
        IsHCParam (L.lam + fun a => (ν a : ℝ)) ∧
        IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) (σν ν) ∧ IsKFinCoefH (σν ν) (fν ν) ∧
        (jNorm2 L (fν ν) μsec = 1 ∨
          ((∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q → L.J (fν ν) (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0) ∧
            ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH (σν ν) f' →
              ∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0))
end PieceB2
section PieceB3
def KKc (D : D7) (Cf Cb ka b G : ℝ) : ℝ :=
  FrC D Cf ka * (b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4) *
    (max 1 (1 / (GsC D ka * G))) ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2))
end PieceB3
section PieceB4
section W
variable (D : D7)
def Fl (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) (l : Fin (D.R.rS + 1)) : ℝ :=
  1 + absV D v (leadMinorK (ptMat γ) (l.val + 1) (by omega)) ^ 2
def NQ (A : ℕ) (p : ℝ) (l : Fin (D.R.rS + 1)) : ℕ :=
  (2 + ⌈p⌉₊) + (if l = Fin.last D.R.rS then (A + 1) / 2 + ⌈p⌉₊ else 0)
end W
end PieceB4
section PieceB5
section Pw
variable {b : ℝ}
end Pw
section Rd
variable (D : D7)
end Rd
end PieceB5
section PieceB6
def sQ (D : D7) (l : Fin (D.R.rS + 1)) : ℝ := (((∏ i : Fin (l.val + 1), alf D i) ^ 2) ^ 2)⁻¹
def EQ (D : D7) (Ch Cf Cb1 Cb2 : ℝ) (SN : ℕ) : ℝ :=
  2 * ((4 + Ch + 2 * Cb1) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * SN) + 2 * Ch * Cf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 +
    Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4 +
    (3 + 3 * Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)
end PieceB6
section PieceB7
def RangeOne (D : D7) (Ch Cg Cg1 Cq Cgf dist : ℝ)
    (Near : (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → Prop)
    (P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop) (A : ℕ) (p : ℝ) : Prop :=
  ∀ (T T' : ℕ) (b : ℝ) (X : BData D Ch Cg T T' b dist), P T T' b X → ∀ v,
    BesselRangeNearParameter D Cg1 Cq (X.L v) (lamSH D.R (D.hc v)) (2 * ∑ l, NQ D A p l) ∧
    ((D.R.rS + 1 : ℕ) : ℝ) * (l1 (X.L v).lam (lamSH D.R (D.hc v)) + (((D.R.rS + 1) * (2 * ∑ l, NQ D A p l) : ℕ) : ℝ)) ≤
      hNC (X.L v).ε (lamSH D.R (D.hc v)) / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ)) ∧
    ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * (2 * ∑ l, NQ D A p l) : ℕ) →
      Near ((X.L v).lam + fun a => (ν a : ℝ)) (lamSH D.R (D.hc v)) ∧
        GapFr D Cgf (X.L v).ε ((X.L v).lam + fun a => (ν a : ℝ))
end PieceB7
section PieceB8
def AQ (D : D7) (Cb2 : ℝ) : ℕ := ⌈Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2⌉₊
def firstBoundConstant (Ch Cf Cb1 Cb2 : ℝ) : ℝ :=
  2 * (4 + Ch + 2 * Cb1) * (Cb2 + 1) + 2 * Ch * Cf + Cb2 + (3 + 3 * Ch) * Cb2
def weightedBoundConstant (Aw Ch Cf Cb1 Cb2 : ℝ) : ℝ :=
  2 * (4 + Ch + 2 * Cb1) * (1 + Aw + Cb2) + 2 * Ch * Cf + Cb2 + (3 + 3 * Ch) * Cb2
end PieceB8
section PieceB9
section Gen
variable {n : ℕ}
end Gen
def XX (D : D7) : ℝ :=
  ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
    (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3)
def NearG (D : D7) (ρ γ₀ : ℝ) (lam' lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) : Prop :=
  l1 lam' lam0 ≤ ρ ∧ AllGaps lam0 γ₀
end PieceB9
section PieceB10
def rhoQ (D : D7) (A : ℕ) (p : ℝ) : ℝ := (((D.R.rS + 1) * (2 * ∑ l, NQ D A p l) : ℕ) : ℝ)
def NumRange (D : D7) (Cg Cg1 Cq Cgf dist γ₀ : ℝ) (A : ℕ) (p : ℝ) : Prop :=
  Cg1 * ((2 * ∑ l, NQ D A p l : ℕ) : ℝ) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ≤ γ₀ ∧
  dist + (((D.R.rS + 1) * (2 * ∑ l, NQ D A p l + D.R.rS + 2) : ℕ) : ℝ) ≤
    min (max (Cg * XX D) γ₀ / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ))) γ₀ / Cq ∧
  dist + rhoQ D A p ≤ max (Cg * XX D) γ₀ - Cgf * XX D ∧
  ((D.R.rS + 1 : ℕ) : ℝ) * (dist + rhoQ D A p) ≤ max (Cg * XX D) γ₀ / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ))
structure InB (D : D7) (Ch Cg Cg1 Cq Cgf Cf Cb1 Cb2 : ℝ) : Prop where
  hCh : 0 ≤ Ch
  hCf : 0 ≤ Cf
  hCb1 : 0 ≤ Cb1
  hCb2 : 0 ≤ Cb2
  hCg : 2 ≤ Cg
  hCg1 : Cg1 ≤ Cg
  hCq : 0 < Cq
  fr : FrameBesselBound D Cgf Cf
  p92 : BesselConjugatesEveryCell D Ch Cg1 Cq Cb1
  fam : ExFamC D Ch Cg1 Cq
end PieceB10
section PieceB11
end PieceB11
section PieceB12
structure WeightedBoundOpenInputs (D : D7) (Ch Aw Cu Cg Cg1 Cq Cg' C1 Cs CA CQ Cb Cb1 Cb2 Cgf1 Cf : ℝ) : Prop where
  bp : TheoremBPrimePointwise D Ch Cg Cb
  ubp : UniformityTheoremBPrime D Ch Cu Cg Cg' Cb
  p90P : PieriNormPairing D Ch Cg Cq
  p91 : BesselLeadingMinorBound D Ch Cg Cq Cb
  p92c : BesselIterationNearParameter D Ch Cg Cq Cb
  fr : FrameBesselBound D Cgf1 Cf
  lit : LitFormalDegree
  fam : ExFamC D Ch Cg1 Cq
  shell : ShellSmooth D
  exp : OneStepCellExpansion D Ch Cg1 Cq Cb1
  bp1 : BpAll D Ch Cg Cb2 (NearG D (0 + rhoQ D (AQ D Cb2) 0) (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3))
  bp3 : BpAll D Ch Cg Cb2 (NearG D (0 + rhoQ D (AQ D Cb2) (Aw * ((D.R.rS : ℝ) + 1) ^ 2))
    (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4))
  besselBoundUnitaryFirst : BpAll D Ch Cg Cb2 (NearG D (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 + rhoQ D (AQ D Cb2) 0)
    (Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3))
  besselBoundUnitaryThird : BpAll D Ch Cg Cb2 (NearG D (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 +
                         rhoQ D (AQ D Cb2) (Aw * ((D.R.rS : ℝ) + 1) ^ 2))
    (max (Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3) (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)))
  pieri : PieriShellBound D Ch Cg Cq C1 CA CQ
  rep : DerivedActionPhaseBound D Ch Cg Cq Cs
  lowK : LowestKTypeRightInvariant D Ch Cg
  jMeas : JMeas D
  phMeas : PhMeas D
  nilpotentFrameMatrix : NumRange D Cg Cg1 Cq Cgf1 (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
    (Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3) (AQ D Cb2) 0
  unitaryRangeCubic : NumRange D Cg Cg1 Cq Cgf1 (Cu * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
    (max (Cg' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3) (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) (AQ D Cb2)
    (Aw * ((D.R.rS : ℝ) + 1) ^ 2)
structure WeightedBoundConstants (Ch Aw Cg Cg1 Cq C1 CardSubmodulesOfIndexLePow C2 Cs CA CQ Cb Cb1 Cb2 Cgf1 Cgf Cf : ℝ) : Prop where
  hCh : 0 ≤ Ch
  hAw : 0 ≤ Aw
  hCf : 0 ≤ Cf
  hCb1 : 0 ≤ Cb1
  hCb2 : 0 ≤ Cb2
  hCg : 2 ≤ Cg
  gap_constant_nonneg : 0 ≤ Cg1
  hCg1 : Cg1 ≤ Cg
  hCq : 1 ≤ Cq
  hCb1b : Cb1 ≤ Cb
  hCK4 : firstBoundConstant Ch Cf Cb1 Cb2 ≤ Cb - 6
  hCK5 : weightedBoundConstant Aw Ch Cf Cb1 Cb2 ≤ Cb - 6
  r1 : 2 * (1 + Aw + Cb2) * Cg1 ≤ Cg
  r2 : (2 + Aw + Cb2) * Cq ^ 2 ≤ Cg
  r3 : 1 + Aw + Cb2 ≤ Cg - Cgf1
  hCgf : Cgf1 ≤ Cgf
  hCs : 0 ≤ Cs
  hC1 : 1 ≤ C1
  twice_smooth_le_first : 2 * Cs ≤ C1
  hCA : 0 ≤ CA
  hCQ : 1 ≤ CQ
  constant_log_relation : 1 + 2 * |Ch| + CA + 3 * (Real.logb 2 CQ + 2) ≤ 2 * CardSubmodulesOfIndexLePow
  hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2
end PieceB12
end Formalism.MainNotions.TheoremBConstants


