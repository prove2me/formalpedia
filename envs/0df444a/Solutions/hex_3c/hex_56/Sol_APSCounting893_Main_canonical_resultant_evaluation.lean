-- Prove2me | solution 1 for APSCounting893.Main.canonical_resultant_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:51:42.474813+00:00
-- url     : https://prove2.me/submissions/72e1fc02-57be-4c86-b416-2a5e0120ae96

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Theorems.hex_69.hex_eb.Thm_APSCounting893_Main_actual_homotopy_product_packets
import Theorems.hex_ca.hex_fb.Thm_APSCounting893_Main_canonical_resultant_affine_product_data
import Theorems.hex_01.hex_d8.Thm_APSCounting893_Main_finite_homotopy_truncation_value
import Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma canonical_resultant_evaluation_proof
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(U s k).IsHomogeneous (degree (x,k.val))) →
        (∀ s,s < N x → ∀ k : Fin (s+1),
          MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) →
        let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
          MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) (U (N x)) := by
  obtain ⟨Prefix,S,M,hPrefix,hS,hM,hPrefixes,hMValue⟩:=
    uniform_resultant_degree_metadata (fun x=>N x+1) degree (binary_add' hN (const 1)) hDegree
  let K : Word → ℕ:=fun x=>M x*d x+1
  have hK : ComputableTidilyInPolyTime K encBits encNat:=binary_add' (binary_mul' hM hd) (const 1)
  obtain ⟨J,base,factor,cj,dj,hJ,hJHeight,hJPos,hJCarry,hBase,hFactor,hPackets⟩:=
    actual_homotopy_product_packets F N d M degree mag sign den j c h hBits hHeight
      hN hd hM hDegree hMag hSign hDen hDenPositive
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    finite_homotopy_truncation_value J N K M degree base factor (j+410358) cj dj
      hJ hJHeight hJPos hN hK hM hDegree hBase hFactor
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+410358+32154=j+442512:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 189 true++x)).trans (hJCarry x)
  · intro x U hLength hPositive hBound hHomogeneous hRestrict
    dsimp only
    let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
      MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)
    intro hCoefficients
    obtain ⟨rho,hRoots,hPDegree,hData⟩:=
      canonical_resultant_affine_product_data (fun k=>degree (x,k)) (N x) (d x) U
        hPositive hBound hHomogeneous hRestrict
    dsimp only at hData
    obtain ⟨hBaseDegree,hFactorDegree,hResult⟩:=hData
    have hTruncationOrder:=hMValue x hLength
    rw [←hTruncationOrder] at hFactorDegree hResult
    let b : Polynomial ℚ:=1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)
    let f : ℕ → ℕ → Polynomial ℚ:=fun s t=>MvPolynomial.eval
      (fun i : Fin (s+1)=>PowerSeries.trunc (M x+1) (rho (s+1) t i))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
          (initialAffineSystemEquation (degreeInitialSet (fun k=>degree (x,k)) (s+1)))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))
    have hFactorBound : ∀ s,s < N x → ∀ t,t < (∏ i : Fin (s+1),degree (x,i.val)) →
        (f s t).natDegree ≤ K x := by
      intro s hs t ht
      exact hFactorDegree s hs t ht
    have hActualPackets:=hPackets x P rho hLength hPositive hBound hPDegree hCoefficients hRoots
    have hActual:=hValue x b f hLength hPositive hBaseDegree hFactorBound hActualPackets
    exact hActual.trans hResult.symm
end APSCounting893.Main
end Component_1

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(U s k).IsHomogeneous (degree (x,k.val))) →
        (∀ s,s < N x → ∀ k : Fin (s+1),
          MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) →
        let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
          MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) (U (N x)) := by
  exact canonical_resultant_evaluation_proof F N d degree mag sign den j c h hBits hHeight hN hd hDegree hMag hSign hDen hDenPositive
