-- Prove2me | Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
-- name    : O3_Stage9Certificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:11:46.804478+00:00
-- url     : https://prove2.me/theorems/38aa1626-d70f-52da-8faf-9c2071e11e82
-- title:
--   Stage9 Certificate
-- statement:
--   Definitions and structural lemmas for Stage9 Certificate, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
namespace O3
namespace Stage9Certificate
noncomputable def ogmgPsi (M fstar : ℝ) (fval gradSq : ℕ → ℝ) (i : ℕ) : ℝ :=
  fval i - fstar - gradSq i / (2 * M)
def ogmgI (psi : ℕ → ℝ) (pairTerm : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  psi i - psi j - pairTerm i j
def ogmgDelta (kappa : ℕ → ℝ) (i : ℕ) : ℝ :=
  kappa (i + 1) - kappa i
def ogmgCertificateRhs (n : ℕ) (kappa psi : ℕ → ℝ)
    (pairTerm : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, kappa (i + 1) * ogmgI psi pairTerm i (i + 1)) +
    (∑ i ∈ Finset.range n,
      ogmgDelta kappa i * ogmgI psi pairTerm n i) + psi n
def ogmgPairingAggregate (n : ℕ) (kappa : ℕ → ℝ)
    (pairTerm : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, kappa (i + 1) * pairTerm i (i + 1)) +
    ∑ i ∈ Finset.range n, ogmgDelta kappa i * pairTerm n i
noncomputable def scalarOgmgNext (theta thetaNext u v vPrev : ℝ) : ℝ :=
  v + ((theta - 1) * (2 * thetaNext - 1) /
      (theta * (2 * theta - 1))) * (v - vPrev) +
    ((2 * thetaNext - 1) / (2 * theta - 1)) * (v - u)
def auditTwo (x0 x1 : ℝ) : ℕ → ℝ
  | 0 => x0
  | 1 => x1
  | _ => 0
noncomputable def auditP (n : ℕ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - 1 / stage9Theta n k) * auditP n g k +
      (1 / stage9Theta n k) * g k
end Stage9Certificate
end O3


