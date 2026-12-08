-- Prove2me | Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
-- name    : Section5Verified_HermiteFixedPointProfile
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T12:15:01.995595+00:00
-- url     : https://prove2.me/theorems/7672e669-1044-51e3-8aaf-912c3654523d
-- title:
--   Fixed-point Hermite profile and integer threshold
-- statement:
--   Defines the fixed-point scalar Hermite evaluator used on the centered bucket. It combines the low-degree Hermite polynomial with a bounded exponential argument and the higher-degree oscillatory formula with phase reduction. The last operation converts the scaled real amplitude into an integer coin threshold.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Mathlib
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile

open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

def scale (p : ℕ) : ℤ := 2^p

noncomputable def encode (p : ℕ) (x : ℝ) : ℤ := ⌊(scale p:ℝ)*x⌋

noncomputable def decode (p : ℕ) (n : ℤ) : ℝ := n/(scale p:ℝ)

def multiply (p : ℕ) (a b : ℤ) : ℤ := (a*b)/scale p

def ratio (p : ℕ) (a b : ℤ) : ℤ := (a*scale p)/b

def squareRoot (p : ℕ) (a : ℤ) : ℤ := Nat.sqrt (a.toNat*(scale p).toNat)

def horner (p : ℕ) (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::as => a+multiply p x (horner p x as)

def clip (a b x : ℤ) : ℤ := max a (min b x)

def square (p : ℕ) (x : ℤ) : ℤ := multiply p x x

def upperRamp (p : ℕ) (u : ℤ) : ℤ :=
  let v := clip 0 (scale p) u
  let v₂ := square p v
  let v₃ := multiply p v v₂
  multiply p v₃ (10*scale p-15*v+6*v₂)

def window (p : ℕ) (u : ℤ) : ℤ :=
  scale p-upperRamp p ((100*square p u-64*scale p)/17)

def phaseReduce (θ period : ℤ) : ℤ :=
  θ-period*((2*θ+period)/(2*period))

structure Constants where
  gridStep : ℤ
  period : ℤ
  boundU : ℤ
  arctanCoefficients : List ℤ
  cosCoefficients : List ℤ
  sinCoefficients : List ℤ
  expCoefficients : List ℤ
  packetScale : ℕ → ℤ
  lowCoefficients : ℕ → List ℤ
  lowExpScale : ℕ

noncomputable def constants (q p N K : ℕ) (γ : ℝ) : Constants :=
  { gridStep := encode p (gridSpacing (2^q))
    period := encode p (2*Real.pi)
    boundU := encode p (9/10)
    arctanCoefficients := List.ofFn fun j : Fin N => encode p
      ((-1:ℝ)^j.val / (2*(j.val:ℝ)+1))
    cosCoefficients := List.ofFn fun j : Fin N => encode p
      ((-1:ℝ)^j.val*(4:ℝ)^(2*j.val) / ((2*j.val).factorial:ℝ))
    sinCoefficients := List.ofFn fun j : Fin N => encode p
      ((-1:ℝ)^j.val*(4:ℝ)^(2*j.val+1) / ((2*j.val+1).factorial:ℝ))
    expCoefficients := List.ofFn fun j : Fin N => encode p
      (((K+1:ℕ):ℝ)^j.val / (j.val.factorial:ℝ))
    packetScale := fun w => encode p (γ*Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q)))
    lowCoefficients := fun k =>
      let d := Real.sqrt (bulkLambda k)
      let c := (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹*(Real.sqrt (k.factorial:ℝ))⁻¹
      let f := Polynomial.hermite k
      List.ofFn (fun j : Fin (f.natDegree+1) =>
        encode p (c*(f.coeff j:ℤ)*(2*d)^j.val))
    lowExpScale := K+1 }

def arctanWord (p : ℕ) (C : Constants) (t : ℤ) : ℤ :=
  multiply p t (horner p (square p t) C.arctanCoefficients)

def signedTrig (p : ℕ) (C : Constants) (k : ℕ) (θ : ℤ) : ℤ :=
  let reduced := phaseReduce θ C.period
  let v := reduced/4
  let t := square p v
  let g := if k%2=0 then horner p t C.cosCoefficients
    else multiply p v (horner p t C.sinCoefficients)
  if (k/2)%2=0 then g else -g

def raw (K q p : ℕ) (C : Constants) (k j : ℕ) : ℤ :=
  let lam := (2*(k:ℤ)+1)*(scale p/2)
  let d := squareRoot p lam
  let x := ((j:ℤ)-(2^(q-1):ℕ))*C.gridStep
  let u := clip (-C.boundU) C.boundU (ratio p x (2*d))
  let u₂ := square p u
  let f := if k<K then
    let exponent := -(multiply p lam u₂)
    let e := horner p (exponent/C.lowExpScale) C.expCoefficients
    multiply p (horner p u (C.lowCoefficients k)) e
  else
    let g := squareRoot p (scale p-u₂)
    let t := ratio p u (scale p+g)
    let θ := multiply p lam (multiply p u g+2*arctanWord p C t)
    ratio p (signedTrig p C k θ) (squareRoot p (multiply p d g))
  let w := (q+(k+1).log2)/2+2
  multiply p (C.packetScale w) (multiply p (window p u) f)

def threshold (K q p : ℕ) (C : Constants) (k j : ℕ) : ℕ :=
  (clip 0 (scale p-1) ((scale p+raw K q p C k j)/2)).toNat

end HermiteIntegerEvaluator


