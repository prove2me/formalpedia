-- Prove2me | solution 1 for RamanujanPetersson.EtArithC1b.curveBridge_frobenius_compatible_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T19:07:36.377888+00:00
-- url     : https://prove2.me/submissions/177bbf97-9728-4c14-9a51-71285709a460

import Mathlib
import Definitions.hex_89.hex_06.Def_RPLib_FX_EC1b_041
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Degeneration

open RamanujanPetersson in
theorem solution
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
    [IsFractionRing k[X] FK]
    (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
    (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
      algebraMap FK (maxUnram k[X] FK) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
    (Λ : Type) [CommRing Λ] [Finite Λ]
    (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
    (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G) :
    ∃ (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
      (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
        (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
          Inert.inertP1 FK (chartA1 k) (τB t).1),
      Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB) ∧
        ∀ y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1,
          eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
            frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc
              (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) := by
  exact RamanujanPetersson.Degeneration.frobBr_A1_uncond p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG
