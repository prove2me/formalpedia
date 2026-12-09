-- Prove2me | Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T18:58:04.957872+00:00
-- url     : https://prove2.me/theorems/9d4a4722-b024-54d2-a888-6a17930de015
-- title:
--   Plane Pairs On Blocks At
-- statement:
--   Definitions and structural lemmas for Plane Pairs On Blocks At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
section Block
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
def BlockDeg (dd : Fin n' → ℕ) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) : Prop :=
  ∀ x : TL J nL r, ∑ c, rho (x, c) + lowP Fr p x * (dPl x + dNo x) = dd (posOf n' (posTL Fr x))
end Block
def MemAtB (sc sL : ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ)
    (Y : ℝ) (N₁ G' cP : ℕ) (dd : Fin n' → ℕ) (F : MvPolynomial (TV n' (m + 1)) (KK O)) : Prop :=
  ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J) (dPl dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ),
    TwistedSubstitutionGrowthBound Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) K sc sL Dt dPl ka →
    ∀ (rho : TL J Dt.nL r × Fin (r + K) → ℕ), BlockDeg Fr p Dt.nL dd rho dPl dNo →
    ∀ (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))),
      IsJProj (normE p K Dt) {fun i => ka i.1 i.2.val} e →
      ∀ nu : TL J Dt.nL r × Fin K →₀ ℕ,
        Dt.XX (planeCoeff nu (oneT e (levImg Fr p hk Dt.nL rho dPl dNo F)))
section MemLin
variable (sc sL : ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  (dd : Fin n' → ℕ)
def memSubB : Submodule (KK O) (MvPolynomial (TV n' (m + 1)) (KK O)) where
  carrier := {F | MemAtB sc sL p O hk Fr deg Y N₁ G' cP dd F}
  add_mem' := by
    intro F G hF hG J _ Dt dPl dNo ka hT rho hb e he nu
    rw [levImg_add, oneT_add, planeCoeff_add]
    exact XX_add Dt (hF J Dt dPl dNo ka hT rho hb e he nu) (hG J Dt dPl dNo ka hT rho hb e he nu)
  zero_mem' := by
    intro J _ Dt dPl dNo ka hT rho hb e he nu
    rw [levImg_zero, oneT_zero, planeCoeff_zero]
    exact XX_zero Dt
  smul_mem' := by
    intro c F hF J _ Dt dPl dNo ka hT rho hb e he nu
    rw [levImg_smul, oneT_smul, planeCoeff_smul]
    exact XX_smul Dt c (hF J Dt dPl dNo ka hT rho hb e he nu)
end MemLin
def topDeg {n' k : ℕ} (ga : TV n' k →₀ ℕ) (t : Fin n') : ℕ := ∑ c, ga (t, c)
def PlanePairsOnBlocksAt (C CLa : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (hk : m + 1 = r + K) (hrk : r ≤ m + 1) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    ∀ (E' : Fin n' → ℕ) (xs : ℤ → SegRing O r K),
      (∀ i : ℕ, i < F.J → xs i ∈ pairSet O r K F (i : ℤ)
        (g2mg p n' r K F (flatDeg lam0) (mStar p F (r + K) (orbitWindowCount r de h x) (p ^ goodG' r de h x)
          (cPrime n' r TT.card c0 cpp cStar)) Y (i : ℤ)) (g2th p n' F (flatDeg lam0) (i : ℤ))) →
    ∀ l : Fin n' × Fin (r + K) →₀ ℕ, IsLabel p F l →
    ∀ ga ∈ (SPR O p F hrk (cPrime n' r TT.card c0 cpp cStar) (p ^ goodG' r de h x)).support,
      MemAtB 0 (1 / 8) p O hk F (flatDeg lam0) Y (orbitWindowCount r de h x) (goodG' r de h x) (cPrime n' r TT.card c0 cpp cStar)
        (fun t => G2d F (flatDeg lam0) E' t + topDeg ga t) (symG p O hk F l ga xs)
def PlanePairsOnBlocks (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Prop :=
  tableLineDegreeFive.admitted D CLa Ck Crk Cdeg → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → PlanePairsOnBlocksAt C CLa
end Formalism.MainNotions.PairMembershipBlocks


