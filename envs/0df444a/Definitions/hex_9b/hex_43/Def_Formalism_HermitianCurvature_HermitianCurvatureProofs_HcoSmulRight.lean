-- Prove2me | Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:17:44.835885+00:00
-- url     : https://prove2.me/theorems/9b43964c-5022-433c-8d17-8263bc8d502d
-- title:
--   Hco Smul Right
-- statement:
--   Definitions and structural lemmas for Hco Smul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
abbrev Co (r : ℕ) := (Fin r → ℂ) × (Fin r → ℂ) × ℂ × ℂ
def cvec (k : ℕ) {r : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (c : Co r) : Fin (2 * r + k + 1) → ℂ :=
  (∑ a, c.1 a • ee k r a) + (∑ a, c.2.1 a • es k r a) + c.2.2.1 • z' + c.2.2.2 • ν'
def hco {r : ℕ} (T' : ℝ) (c d : Co r) : ℂ :=
  (∑ a, c.1 a * conj (d.2.1 a)) + (∑ a, c.2.1 a * conj (d.1 a)) - (T' : ℂ) * c.2.2.1 * conj d.2.2.1 +
    c.2.2.2 * conj d.2.2.2
section lin
variable {r : ℕ} (T' : ℝ)
end lin
section vec
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}
end vec
section formulas
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
def kap : Fin (r + 1) → ℂ := fun b => Zm.adjugate b (Fin.last r)
def nk : ℝ := ∑ b, Complex.normSq (kap Zm b)
def ph : ℂ := Zm.det / ((‖Zm.det‖ : ℝ) : ℂ)
def sGT : ℝ := Real.sqrt (gPoly (T * T') Zm / T)
def sGT' : ℝ := Real.sqrt (gPoly (T * T') Zm / T')
def al (b : Fin (r + 1)) : ℂ := -(Zm (Fin.last r) b) / ((Real.sqrt (T * T') : ℝ) : ℂ)
def be (b : Fin (r + 1)) : ℂ := conj (kap Zm b) / ((nk Zm : ℝ) : ℂ) * ((sGT T T' Zm : ℝ) : ℂ) * ph Zm
def Heta (b c : Fin (r + 1)) : ℂ :=
  -((T' : ℝ) : ℂ) * al T T' Zm b * conj (al T T' Zm c) + be T T' Zm b * conj (be T T' Zm c)
def Ap (b c : Fin (r + 1)) : ℂ := if b = Fin.last r ∧ c = Fin.last r then -((T' : ℝ) : ℂ) else 0
def Rm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun c b => Ap T' b c - Heta T T' Zm b c
def Qm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun c b => kap Zm c * conj (kap Zm b) / ((nk Zm : ℝ) : ℂ)
def Pm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := 1 - Qm Zm
def Km : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (1 / 2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm) + Pm Zm * Rm T T' Zm * Qm Zm
def Mf : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (Zm⁻¹)ᴴ * Km T T' Zm
def xco (b : Fin (r + 1)) : Co r :=
  (fun a => Mf T T' Zm a.castSucc b, fun a => Zm a.castSucc b, al T T' Zm b, be T T' Zm b)
def fco (a : Fin (r + 1)) : Co r :=
  (fun a' => if a = a'.castSucc then 1 else 0, 0, if a = Fin.last r then ((Real.sqrt (T / T') : ℝ) : ℂ) else 0, 0)
def y0 (b : Fin r) : Co r := ∑ a, (Zm⁻¹)ᴴ a b.castSucc • fco T T' a
def ysco (b : Fin r) : Co r :=
  y0 T T' Zm b - (1 / 2 : ℂ) • ∑ c : Fin r, hco T' (y0 T T' Zm b) (y0 T T' Zm c) • xco T T' Zm c.castSucc
def cofco : Co r := ∑ a, conj (Zm.adjugate (Fin.last r) a) • fco T T' a
def pco : Co r :=
  cofco T T' Zm - (∑ c : Fin r, hco T' (cofco T T' Zm) (ysco T T' Zm c) • xco T T' Zm c.castSucc) -
    (∑ b : Fin r, hco T' (cofco T T' Zm) (xco T T' Zm b.castSucc) • ysco T T' Zm b) +
    (hco T' (cofco T T' Zm) (xco T T' Zm (Fin.last r)) / ((T' : ℝ) : ℂ)) • xco T T' Zm (Fin.last r)
def nco : Co r := (ph Zm / ((sGT' T T' Zm : ℝ) : ℂ)) • pco T T' Zm
end formulas
section images
variable {k r : ℕ}
def Yv (z' ν' : Fin (2 * r + k + 1) → ℂ) (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ
  | Sum.inl (Sum.inl b) => cvec k z' ν' (xco T T' Zm b.castSucc)
  | Sum.inl (Sum.inr b) => cvec k z' ν' (ysco T T' Zm b)
  | Sum.inr j => ![cvec k z' ν' (xco T T' Zm (Fin.last r)), cvec k z' ν' (nco T T' Zm)] j
def secM (z' ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (T T' : ℝ)
    (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : B.Mat k r :=
  m₀ * smat (Hpk k r) (uB z' ν') (wB z' ν' (Real.sqrt T')) (Yv z' ν' T T' Zm)
end images
end
end Formalism.FourierDecayAlt.P.PBI


