-- Prove2me | solution 1 for RamanujanPetersson.MomentB.fourthMoment_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:11:27.511819+00:00
-- url     : https://prove2.me/submissions/ba082372-9994-4044-b2d3-085da47915ca

import Mathlib
import Definitions.hex_a6.hex_05.Def_RPLib_FX_MoB_037
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial IsLocalRing
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.MomentB

open RamanujanPetersson in
theorem solution
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ]
    (ψ : AddChar Fq Λ) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)
    (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F)
    (hFr : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N : ℕ) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : RamanujanPetersson.EtH2W.UpperTriv K F (N : ℚ))
    (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]
(h2 : (2 : K) ≠ 0) (he : 2 < N) (r0 : ℕ) (hK : RamanujanPetersson.AuxSheaf.K4C Fq K Λ ψ F N 2 r0)
    (hRG : C4.FreeClosedStalks Λ (RamanujanPetersson.EtCupB.auxRbar Fq K Λ ψ F N 2))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 2)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 2)) 4))
    {G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hGe : G = RamanujanPetersson.AuxSheaf.auxR Fq K Λ ψ F N 2 1)
    (hG : IsLisseProj Λ G) (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n t : ℕ}
    (hc : 2 * (t * (2 + Nat.card (O ⧸ maximalIdeal O) ^ t)) < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    (hB : H2Bound K Λ F (Nat.card (O ⧸ maximalIdeal O) ^ t))
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b
      (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
        (redGL Λ r γ : Matrix d d Λ)) :
    RamanujanPetersson.Larsen.M4 (redGL L r).range ≤ 2 := by
  exact RamanujanPetersson.MomentB.M4_le_two_auxR p Fq K Λ ψ l hl hlp m hm hΛ' F hF hFr N hN hpN hψ hFb FK h2 he r0 hK hRG iV hV1 hV2 hV hGe hG hD
    hsur hc hkill hker hB b r hσ
