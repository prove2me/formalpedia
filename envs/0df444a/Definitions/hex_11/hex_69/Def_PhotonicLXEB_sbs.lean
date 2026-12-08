-- Prove2me | Definitions.hex_11.hex_69.Def_PhotonicLXEB_sbs
-- name    : PhotonicLXEB_sbs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:55.593478+00:00
-- url     : https://prove2.me/theorems/1169b4a7-1ed8-5f1c-b73d-0dd89327d61d
-- title:
--   Scattershot Boson Sampling: $\mathrm{LXE}_{\mathrm{ref,SBS}}(m,n,d)$ and $\mathrm{AC}_{\mathrm{SBS}}(m,n,d)$
-- statement:
--   With $d\le m$ two-mode squeezed sources, postselected on $n$ photons in each leg, the interferometer receives, conditioned on the heralding pattern $\mathbf m\in\mathcal S_{d,n}$, the Fock input $|\mathbf m\rangle=|m_1,\dots,m_d,0,\dots,0\rangle$ on $m$ modes.
--   - $\mathrm{LXE}_{\mathrm{ref,SBS}}(m,n,d)=|\mathcal S_{d,n}|^{-2}\sum_{\mathbf m\in\mathcal S_{d,n}}\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf m\rangle\langle\mathbf m|)$ (Eq. (54)).
--   - $\mathrm{AC}_{\mathrm{SBS}}(m,n,d)=|\mathcal S_{m,n}|\,|\mathcal S_{d,n}|\,\mathrm{LXE}_{\mathrm{ref,SBS}}(m,n,d)$ (Eq. (96)).
--
--   **Formalization Note** The definition is Eq. (54), which the paper derives from the postselected distribution (53); the squeezing parameter drops out. Used for $1\le d\le m$.
-- source:
--   arXiv:2604.15258v2, Sec. VI B, Eqs. (52)-(54), pp. 13-14; Eq. (96), p. 21

import Mathlib
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef

namespace PhotonicLXEB

/-!
# Scattershot Boson Sampling: reference value `LXE_ref,SBS(m, n, d)` and score `AC_SBS(m, n, d)`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Sec. VI B, Eqs. (52)–(54), pp. 13–14;
Eq. (96), p. 21.

`d ≤ m` two-mode squeezed sources; one leg of each pair enters the `m`-mode interferometer, the
other is measured, and the experiment is postselected on `n` photons in each leg. Conditioned on the
heralding pattern `m ∈ S_{d,n}` the interferometer receives the Fock input `|m⟩` on its first `d`
modes and vacuum on the other `m − d` (`padOcc m v`), so (Eq. (54))
`LXE_ref,SBS(m, n, d) = |S_{d,n}|⁻² Σ_{m∈S_{d,n}} LXE^{(n)}_ref(|m⟩⟨m|)`, and (Eq. (96))
`AC_SBS(m, n, d) = |S_{m,n}| |S_{d,n}| LXE_ref,SBS(m, n, d)`. The squeezing parameter drops out after
postselection (Eq. (53)). Used for `1 ≤ d ≤ m`.
-/

/-- `LXE_ref,SBS(m, n, d) = |S_{d,n}|⁻² Σ_{m∈S_{d,n}} LXE^{(n)}_ref(|m⟩⟨m|)` (Eq. (54)), the heralded
Fock input `|m⟩` padded with `m − d` empty modes. -/
noncomputable def lxeRefSBS (m n d : ℕ) : ℝ :=
  (((occPatterns d n).card : ℝ) ^ 2)⁻¹ *
    ∑ v ∈ occPatterns d n, lxeRef (fockProj (n := n) (padOcc m v))

/-- `AC_SBS(m, n, d) = |S_{m,n}| |S_{d,n}| LXE_ref,SBS(m, n, d)` (Eq. (96)). -/
noncomputable def acSBS (m n d : ℕ) : ℝ :=
  ((occPatterns m n).card : ℝ) * ((occPatterns d n).card : ℝ) * lxeRefSBS m n d

end PhotonicLXEB


