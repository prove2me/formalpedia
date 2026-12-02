-- Prove2me | Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
-- name    : GL2QFT_Circuits_ShorCleanRecovery
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T14:40:34.552436+00:00
-- url     : https://prove2.me/theorems/672d2a4e-b52b-5ecc-8333-26470a83da3c
-- title:
--   Coherent compute-copy-uncompute recovery and native register embedding
-- statement:
--   Let $U$ be a unitary on a finite work space, let $i$ be its input basis label, and let $r$ read a classical answer from the work register. Coherent recovery computes $U|i\rangle$, copies $r$ into a fresh answer register, then applies $U^\dagger$ to the work register:
--   $$C_{U,r}|i\rangle=(I\otimes U^\dagger)\sum_j (U|i\rangle)_j\,|r(j)\rangle|j\rangle.$$
--   The associated failure mass is the sum of squared amplitudes where the read answer differs from the desired answer. A preserved reference register records the original input. The native encoding stores the reference, the copied answer, and the work word XORed with the padded input word, so the ideal recovered state has zero work bits. These definitions support operator-norm analysis of clean coherent discrete-logarithm recovery.
-- source:
--   Coherent cleanup for the amplified Shor reduction in the Quantum Fourier transform toolbox mission; arXiv:2608.28573, Section 6.4.1.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms

namespace ShorCleanSemanticsRL
variable {A K X : Type} [Fintype A] [Fintype K] [Fintype X]

def basis (i : K) : EuclideanSpace ℂ K := ket i

def fiber (v : EuclideanSpace ℂ (A×K)) (a : A) : EuclideanSpace ℂ K :=
  WithLp.toLp 2 (fun k=>v (a,k))

def liftUnitary (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (A×K)) : EuclideanSpace ℂ (A×K) :=
  WithLp.toLp 2 (fun p=>u (fiber v p.1) p.2)

def slot (a : A) (v : EuclideanSpace ℂ K) : EuclideanSpace ℂ (A×K) :=
  WithLp.toLp 2 (fun p=>if p.1=a then v p.2 else 0)

def graph (read : K→A) (v : EuclideanSpace ℂ K) : EuclideanSpace ℂ (A×K) :=
  WithLp.toLp 2 (fun p=>if p.1=read p.2 then v p.2 else 0)

def badMass (read : K→A) (a : A) (v : EuclideanSpace ℂ K) : ℝ :=
  ∑ k,if read k=a then 0 else ‖v k‖^2

def clean (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K) (read : K→A) (i : K) : EuclideanSpace ℂ (A×K) :=
  liftUnitary u.symm (graph read (u (basis i)))

def controlled (ψ : EuclideanSpace ℂ X) (v : X→EuclideanSpace ℂ K) : EuclideanSpace ℂ (X×K) :=
  WithLp.toLp 2 (fun p=>ψ p.1*v p.1 p.2)

end ShorCleanSemanticsRL

open ShorCleanSemanticsRL

namespace ShorCleanCodesRL
variable {T R X : Type} [Fintype T] [Fintype R] [Fintype X]

def push (e : T→R) (v : EuclideanSpace ℂ T) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 (fun r=>∑ t,if e t=r then v t else 0)

def nativeCode {m W w : ℕ} (cx : X→Qubits m) (p : X×(Qubits W×Qubits w)) : Qubits (m+(W+w)) :=
  Fin.append (cx p.1) (Fin.append p.2.1 (fun j=>xor (p.2.2 j) (padTo w (cx p.1) j)))

def readOut {W w : ℕ} (hw : W ≤ w) (q : Qubits w) : Qubits W := fun j=>q (Fin.castLE hw j)

end ShorCleanCodesRL

open ShorCleanCodesRL


