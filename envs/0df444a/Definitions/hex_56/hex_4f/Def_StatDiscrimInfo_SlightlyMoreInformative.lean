-- Prove2me | Definitions.hex_56.hex_4f.Def_StatDiscrimInfo_SlightlyMoreInformative
-- name    : StatDiscrimInfo_SlightlyMoreInformative
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:46.656763+00:00
-- url     : https://prove2.me/theorems/564f42d6-9d48-50ca-9dc2-b3f853d6afdd
-- title:
--   Definition 2: slightly more informative
-- statement:
--   **Definition 2** (p. 21). For a firm $A$, a perception $q$, $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$ and a garbling kernel $g$, $\langle S',\pi'\rangle$ is slightly more informative than $\langle S,\pi\rangle$ for $A$ at $q$ if $\hat a_s=\hat a'_{s'}$ for all $s,s'$ with $g(s\mid s')>0$.
--
--   **Formalization Note.** The selections $\hat a$, $\hat a'$ (at perception $q$) and the kernel $g$ are explicit arguments; theorems state the selection and garbling hypotheses.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Definition 2, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections

namespace StatDiscrimInfo

/-- **Slightly more informative** (arXiv:2508.20053v3, Definition 2, p. 21): for a firm `A`, a
perception `q`, signal structures `⟨S',π'⟩ ≿_G ⟨S,π⟩` and a garbling kernel `g` from `⟨S',π'⟩` to
`⟨S,π⟩`, `⟨S',π'⟩` is slightly more informative than `⟨S,π⟩` for `A` at `q` if `â_s = â'_{s'}` for
all `s ∈ S`, `s' ∈ S'` with `g(s|s') > 0`.

**Formalization Note.** The selections `â` (for `A` at `q` and `⟨S,π⟩`) and `â'` (for `A` at `q`
and `⟨S',π'⟩`) and the kernel `g` are explicit arguments; theorems carry the hypotheses
`IsSelection A q σ â`, `IsSelection A q σ' â'` and `IsGarbling σ' σ g`. -/
def SlightlyMoreInformative {Θ S S' : Type*} (g : S → S' → ℝ) (â : S → Θ → ℝ)
    (â' : S' → Θ → ℝ) : Prop :=
  ∀ s s', 0 < g s s' → â s = â' s'

end StatDiscrimInfo


