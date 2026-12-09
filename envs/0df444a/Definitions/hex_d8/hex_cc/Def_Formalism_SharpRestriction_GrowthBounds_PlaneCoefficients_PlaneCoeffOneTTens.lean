-- Prove2me | Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T20:41:20.406454+00:00
-- url     : https://prove2.me/theorems/d8cc7acd-2d5a-5593-9427-f48cfc988b4a
-- title:
--   Plane Coeff One TTens
-- statement:
--   Definitions and structural lemmas for Plane Coeff One TTens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean

import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
def tens {σ τ Kf : Type} [Field Kf] (A : MvPolynomial σ Kf) (G : MvPolynomial τ Kf) :
    MvPolynomial σ (MvPolynomial τ Kf) :=
  ∑ mo ∈ A.support, monomial mo (A.coeff mo • G)
def compD {ι : Type} {s : ℕ} {Kf : Type} [Field Kf] (d : ι → ℕ) (H : MvPolynomial (ι × Fin s) Kf) :
    MvPolynomial (ι × Fin s) Kf :=
  ∑ mo ∈ H.support.filter (fun mo => ∀ x, multideg mo x = d x), monomial mo (H.coeff mo)
section Lev
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
def levP (F : MvPolynomial (TV n' (m + 1)) (KK O)) : MvPolynomial (TL J nL r × Fin r) (KK O) :=
  ∑ mo ∈ F.support, monomial (plMon Fr p hk nL mo) (F.coeff mo)
def levN (F : MvPolynomial (TV n' (m + 1)) (KK O)) : MvPolynomial (TL J nL r × Fin K) (KK O) :=
  ∑ mo ∈ F.support, monomial (noMon Fr p hk nL mo) (F.coeff mo)
end Lev
section Fac
variable (p : ℕ) {n' m r K : ℕ} [NeZero n'] (O : Type) [CommRing O] [IsDomain O] (hk : m + 1 = r + K) (F : Frames n' r)
def zPl (A : ℤ → MvPolynomial (ℤ × Fin r) O) (l : Fin n' × Fin (r + K) →₀ ℕ) (ga : TV n' (m + 1) →₀ ℕ) :
    MvPolynomial (TV n' (m + 1)) (KK O) :=
  MvPolynomial.map (algebraMap O (KK O))
    (rename (castV hk) ((∏ j ∈ Finset.range F.J, phSeg O K p F (j : ℤ) (plEmb O r K (A j))) * monomial l 1) *
      monomial ga 1)
def zNo (G : ℤ → MvPolynomial (ℤ × Fin K) O) : MvPolynomial (TV n' (m + 1)) (KK O) :=
  MvPolynomial.map (algebraMap O (KK O))
    (rename (castV hk) (∏ j ∈ Finset.range F.J, phSeg O K p F (j : ℤ) (nmEmb O r K (G j))))
end Fac
def PlaneEven {n' k : ℕ} (r : ℕ) (ga : TV n' k →₀ ℕ) : Prop := ∀ v : TV n' k, ga v ≠ 0 → v.2.val < r ∧ Even v.1.val
def TieS {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {p : ℕ} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {J : ℕ} (Dt : SignedChainData p O r J) : Prop :=
  J = Fr.J ∧
  (∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) ∧
  (∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val))) ∧
  (∀ j (mm : Fin r), Dt.gP j mm = (Fr.fr (segZ j + 1) (r - 1) - Fr.fr (segZ j) (r - 1)).toNat) ∧
  (∀ j, Dt.nch j = Dt.nL j + 1) ∧
  (∀ j (i : Fin (Dt.nch j)), Dt.chain j i = {x | x.isRight} ∪ {x | ∃ l : Fin (Dt.nL j), x = Sum.inl l ∧ l.val < i.val})
def RestT : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n' r K m : ℕ) [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    (hk : m + 1 = r + K) (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ →
    ∀ (J : ℕ) [NeZero J] (nL : ZMod J → ℕ), J = Fr.J → (∀ j, nL j = (Fr.LLset (segZ j)).card) →
    ∀ (A : ℤ → MvPolynomial (ℤ × Fin r) O) (G : ℤ → MvPolynomial (ℤ × Fin K) O),
      (∀ i : ℕ, i < Fr.J → A i ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters i}) →
      (∀ i : ℕ, i < Fr.J → G i ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters i ∧ ¬ Fr.IsW i v.1}) →
    ∀ (l : Fin n' × Fin (r + K) →₀ ℕ), IsLabel p Fr l →
    ∀ (ga : TV n' (m + 1) →₀ ℕ), PlaneEven r ga →
    ∀ (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ),
      levImg Fr p hk nL rho dPl dNo (symG p O hk Fr l ga fun z => plEmb O r K (A z) * nmEmb O r K (G z)) =
        if InLow Fr p hk nL rho (l.mapDomain (castV hk) + ga) then
          tens (compD dPl (levP Fr p hk nL (zPl p O hk Fr A l ga))) (compD dNo (levN Fr p hk nL (zNo p O hk Fr G)))
        else 0
def RestN : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n' r K m : ℕ) [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero (KK O)], UniformizedDVR p O → AdmissibleDVR p n' O →
    ∀ (hk : m + 1 = r + K) (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → Even n' →
    ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), TieS Fr Dt →
    ∀ (G : ℤ → MvPolynomial (ℤ × Fin K) O),
      (∀ i : ℕ, i < Fr.J → G i ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters i ∧ ¬ Fr.IsW i v.1}) →
    ∀ (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
      (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))),
      IsJProj (normE p K Dt) {fun i => ka i.1 i.2.val} e →
      e (compD dNo (levN Fr p hk Dt.nL (zNo p O hk Fr G))) ≠ 0 →
      ∀ (j : ZMod J) (u : ℕ), u < Dt.nL j + r → ∀ M : ℤ,
        (lam1S LZ {y | y < posU Fr (Dt.nL j) (segZ j) u} (G (segZ j)) ≤ ((M : ℤ) : WithBot ℤ) → ka j u 0 ≤ M) ∧
        (lam1S LZ {y | y ≤ posU Fr (Dt.nL j) (segZ j) u} (G (segZ j)) ≤ ((M : ℤ) : WithBot ℤ) → ka j (u + 1) 0 ≤ M)
def RestTh : Prop :=
  ∀ (p : ℕ) (n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O]
    (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ →
    ∀ (deg : Fin n' → ℕ) (Y : ℝ) (mS : ℕ) (J : ℕ) [NeZero J] (nL : ZMod J → ℕ), J = Fr.J →
      (∀ j, nL j = (Fr.LLset (segZ j)).card) →
    ∀ (j : ZMod J) (A : MvPolynomial (ℤ × Fin r) O) (G : MvPolynomial (ℤ × Fin K) O) (M : ℤ → ℤ),
      A ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters (segZ j)} →
      (∀ x ∈ Fr.letters (segZ j), ¬ Fr.IsW (segZ j) x →
        (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
            ((M x + g2mg p n' r K Fr deg mS Y (segZ j) x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
        (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
            ((M x + g2mg p n' r K Fr deg mS Y (segZ j) x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
        geR (valS LZ {y | y < x} A) (g2th p n' Fr deg (segZ j) x)) →
    ∀ (ka : ZMod J → ℕ → Fin K → ℤ),
      (∀ u : ℕ, u < nL j + r → ∀ M' : ℤ,
        (lam1S LZ {y | y < posU Fr (nL j) (segZ j) u} G ≤ ((M' : ℤ) : WithBot ℤ) → ka j u 0 ≤ M') ∧
        (lam1S LZ {y | y ≤ posU Fr (nL j) (segZ j) u} G ≤ ((M' : ℤ) : WithBot ℤ) → ka j (u + 1) 0 ≤ M')) →
      ∀ u : ℕ, u < nL j + r →
        geZ (valS LZ {y | y < posU Fr (nL j) (segZ j) u} A) (thStar Fr p deg Y (r + K) mS nL K ka j u)
def dwB {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) {p : ℕ} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)
    (dPl : TL J Dt.nL r → ℕ) (mo₀ : TV n' (m + 1) →₀ ℕ) (j : ZMod J) : ℝ :=
  ∑ m' : Fin r, ((dPl ⟨j - 1, Sum.inr m'⟩ - multideg (plMon Fr p hk Dt.nL mo₀) ⟨j - 1, Sum.inr m'⟩ : ℕ) : ℝ) /
    (Dt.P (j - 1) m' : ℝ)
def RestPl : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n' r K m : ℕ) [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero (KK O)]
    (hk : m + 1 = r + K) (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → Even n' →
    ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), TieS Fr Dt → 2 ≤ J →
    ∀ (A : ℤ → MvPolynomial (ℤ × Fin r) O),
      (∀ i : ℕ, i < Fr.J → A i ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters i}) →
    ∀ (l : Fin n' × Fin (r + K) →₀ ℕ), IsLabel p Fr l →
    ∀ (ga : TV n' (m + 1) →₀ ℕ), PlaneEven r ga →
    ∀ (t : ZMod J → ℕ → ℝ),
      (∀ (j : ZMod J) (u : ℕ), u < Dt.nL j + r →
        geZ (valS LZ {y | y < posU Fr (Dt.nL j) (segZ j) u} (A (segZ j))) (t j u)) →
    ∀ (dPl : TL J Dt.nL r → ℕ),
      (∀ (rho' : (ZMod J × Fin r) × Fin r → ℕ) (j : ZMod J) (i : Fin (Dt.nch j)),
        geZ (valS Dt.modelLet (Dt.chainML j i)
          (Dt.Fdig rho' (compD dPl (levP Fr p hk Dt.nL (zPl p O hk Fr A l ga))))) (t j i.val)) ∧
      ∀ (j : ZMod J) (mm : Fin r), mm.val + 2 ≤ r →
        geZ (valS Dt.trueLet (Dt.TSet j mm) (compD dPl (levP Fr p hk Dt.nL (zPl p O hk Fr A l ga))))
          (t j (Dt.nL j + (r - 1 - mm.val)) - dwB Fr hk Dt dPl (l.mapDomain (castV hk) + ga) j)
def RestSP : Prop :=
  ∀ (p n' r k : ℕ) [NeZero n'] (R : Type) [CommRing R] (F : Frames n' r) (hrk : r ≤ k) (c' Q L₁ N₁ : ℕ),
    F.Valid L₁ N₁ → Even n' → 1 ≤ r → ∀ ga ∈ (SPR R p F hrk c' Q).support, PlaneEven r ga
def RestArithStep (C CLa : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (hk : m + 1 = r + K) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    2 ≤ F.J ∧
    ∀ (E' : Fin n' → ℕ) (l : Fin n' × Fin (r + K) →₀ ℕ), IsLabel p F l →
    ∀ (ga : TV n' (m + 1) →₀ ℕ), PlaneEven r ga →
    ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), TieS F Dt →
    ∀ (dPl dNo : TL J Dt.nL r → ℕ) (rho : TL J Dt.nL r × Fin (r + K) → ℕ),
      BlockDeg F p Dt.nL (fun t => G2d F (flatDeg lam0) E' t + topDeg ga t) rho dPl dNo →
      InLow F p hk Dt.nL rho (l.mapDomain (castV hk) + ga) →
      ∀ (jj : ZMod J) (mm : Fin r), mm.val + 2 ≤ r →
        dwB F hk Dt dPl (l.mapDomain (castV hk) + ga) jj ≤
          1 / 8 * slU F p (flatDeg lam0) Y (r + K) Dt.nL jj (Dt.nL jj + (r - 1 - mm.val))
end Formalism.MainNotions.PairMembershipBlocks


