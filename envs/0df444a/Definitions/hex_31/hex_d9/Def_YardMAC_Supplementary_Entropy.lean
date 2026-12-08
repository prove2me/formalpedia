-- Prove2me | Definitions.hex_31.hex_d9.Def_YardMAC_Supplementary_Entropy
-- name    : YardMAC_Supplementary_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:55.124812+00:00
-- url     : https://prove2.me/theorems/31d99f81-b5d8-5732-9218-d570641123a5
-- title:
--   Coherent information $I_c(A\rangle B)$ and the four-party marginals $\rho_{AC}$, $\rho_{BD}$
-- statement:
--   All systems are finite-dimensional and entropies are in bits ($\log=\log_2$, $0\log0=0$). For an operator $\omega_{AB}$ on $\mathbb C^{A}\otimes\mathbb C^{B}$ with $\omega_B=\operatorname{Tr}_A\omega_{AB}$, the **coherent information** is
--   $$I_c(A\rangle B)_\omega=-H(A|B)_\omega=H(B)-H(AB)=H(\omega_B)-H(\omega_{AB}),$$
--   $H$ the von Neumann entropy.
--
--   For an operator $\rho$ on $ABCD$, written on $(\mathbb C^A\otimes\mathbb C^B)\otimes(\mathbb C^C\otimes\mathbb C^D)$, the marginals are
--   $$\rho_{AC}=\operatorname{Tr}_{BD}\rho,\qquad(\rho_{AC})_{(a,c),(a',c')}=\sum_{b,d}\rho_{((a,b),(c,d)),((a',b),(c',d))},$$
--   $$\rho_{BD}=\operatorname{Tr}_{AC}\rho,\qquad(\rho_{BD})_{(b,d),(b',d')}=\sum_{a,c}\rho_{((a,b),(c,d)),((a,b'),(c,d'))}.$$
--
--   **Formalization Note** Built on the published `vnEntropy` (bits), `traceLeft` (partial trace over the first factor) and `conditionalEntropy` ($H(XY)-H(Y)$); a sanity example checks $I_c(A\rangle B)=-H(A|B)$ with that published conditional entropy. The coherent information is defined locally because no published platform definition of the state form $I_c(A\rangle B)$ exists (the matching `WildeQIT` items are not yet published).
-- source:
--   arXiv:quant-ph/0506050v1, Section 3.4 (coherent information), p. 47; Lemma 8, p. 81

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67

/-!
# Coherent information and four-party marginals (Yard, arXiv:quant-ph/0506050v1)

Built on published primitives (all finite-dimensional, entropies in bits):
* `QAlgorithms.vnEntropy ρ = −Tr ρ log₂ ρ` (`0 log 0 = 0`), p. 39 (PDF 48);
* `QAlgorithms.traceLeft` — partial trace over the FIRST tensor factor;
* `QAlgorithms.Papers.Independent.Information100.P67.conditionalEntropy ρ = H(XY) − H(Y)` for
  `ρ` on `X × Y`, p. 42 (PDF 51).
-/

noncomputable section

namespace YardMAC.Supplementary

open QAlgorithms

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Coherent information of a bipartite state, §3.4, p. 47 (PDF 56):
`I_c(A⟩B)_ω = −H(A|B)_ω = H(B) − H(AB)`, with `ω_B = Tr_A ω_{AB}` and entropies in bits. -/
def coherentInfo (ω : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy (traceLeft ω) - vnEntropy ω

/-- The `AC` marginal `Tr_{BD} ρ` of a four-party operator on `(A × B) × (C × D)` (p. 81, PDF 90):
`(ρ_{AC})_{(a,c),(a',c')} = Σ_{b,d} ρ_{((a,b),(c,d)),((a',b),(c',d))}`. -/
def acMarginal (ρ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ) :
    Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun i j => ∑ b, ∑ d, ρ ((i.1, b), (i.2, d)) ((j.1, b), (j.2, d))

/-- The `BD` marginal `Tr_{AC} ρ` of a four-party operator on `(A × B) × (C × D)` (p. 81, PDF 90):
`(ρ_{BD})_{(b,d),(b',d')} = Σ_{a,c} ρ_{((a,b),(c,d)),((a,b'),(c,d'))}`. -/
def bdMarginal (ρ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ) :
    Matrix (B × D) (B × D) ℂ :=
  Matrix.of fun i j => ∑ a, ∑ c, ρ ((a, i.1), (c, i.2)) ((a, j.1), (c, j.2))

/-- Sanity check: `I_c(A⟩B)` is `−H(A|B)` with the published conditional entropy. -/
example (ω : Matrix (A × B) (A × B) ℂ) :
    coherentInfo ω =
      -QAlgorithms.Papers.Independent.Information100.P67.conditionalEntropy ω := by
  simp [coherentInfo, QAlgorithms.Papers.Independent.Information100.P67.conditionalEntropy]

/-- Sanity check: tracing `C` out of the `AC` marginal is the `A` marginal computed directly. -/
example (ρ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ) (c c' : C) :
    traceLeft (acMarginal ρ) c c' =
      ∑ a, ∑ b, ∑ d, ρ ((a, b), (c, d)) ((a, b), (c', d)) := by
  simp [traceLeft, acMarginal]

end YardMAC.Supplementary


