-- Prove2me | Definitions.hex_10.hex_bf.Def_MehtaSchwabRG_Defs
-- name    : MehtaSchwabRG_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-02T21:37:03.191675+00:00
-- url     : https://prove2.me/theorems/10bfd5ba-0439-5dc2-84e2-77d97ece39df
-- title:
--   Variational RG / RBM setup (coupling operator, coarse-grained and RBM Hamiltonians)
-- statement:
--   Finite-spin setup for the Mehta–Schwab mapping: the coupling operator $T(v,h)=-E(v,h)+H(v)$ (Eq. 18), the coarse-grained RG Hamiltonian $H^{RG}$ (Eq. 6), the RBM hidden and visible Hamiltonians (Eqs. 15, 14), and the RBM conditional probability $p(h\mid v)$. Configuration types are finite and nonempty so all partition sums are positive.
-- source:
--   Mehta & Schwab, An exact mapping between the Variational Renormalization Group and Deep Learning, arXiv:1410.3831 (2014), https://arxiv.org/abs/1410.3831

import Mathlib

open Finset Real

namespace MehtaSchwabRG

variable {V Hid : Type*} [Fintype V] [Nonempty V] [Fintype Hid] [Nonempty Hid]

/-- The variational RG / RBM coupling operator `T(v,h) = -E(v,h) + H(v)` (Eq. 18). -/
noncomputable def couplingT (H : V → ℝ) (E : V → Hid → ℝ) (v : V) (h : Hid) : ℝ :=
  -E v h + H v

/-- Coarse-grained RG Hamiltonian (Eq. 6): `exp(-H_RG(h)) = ∑_v exp(T(v,h) - H(v))`. -/
noncomputable def hamiltonianRG (H : V → ℝ) (E : V → Hid → ℝ) (h : Hid) : ℝ :=
  -log (∑ v, exp (couplingT H E v h - H v))

/-- RBM hidden-unit Hamiltonian (Eq. 15): `exp(-H_RBM(h)) = ∑_v exp(-E(v,h))`. -/
noncomputable def hamiltonianRBMHidden (E : V → Hid → ℝ) (h : Hid) : ℝ :=
  -log (∑ v, exp (-E v h))

/-- RBM visible-unit Hamiltonian (Eq. 14): `exp(-H_RBM(v)) = ∑_h exp(-E(v,h))`. -/
noncomputable def hamiltonianRBMVisible (E : V → Hid → ℝ) (v : V) : ℝ :=
  -log (∑ h, exp (-E v h))

/-- RBM conditional probability `p(h|v) = exp(-E(v,h)) / ∑_h' exp(-E(v,h'))`. -/
noncomputable def condProb (E : V → Hid → ℝ) (v : V) (h : Hid) : ℝ :=
  exp (-E v h) / ∑ h', exp (-E v h')

end MehtaSchwabRG


