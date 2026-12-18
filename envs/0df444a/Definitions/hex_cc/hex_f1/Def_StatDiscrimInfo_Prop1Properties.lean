-- Prove2me | Definitions.hex_cc.hex_f1.Def_StatDiscrimInfo_Prop1Properties
-- name    : StatDiscrimInfo_Prop1Properties
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:11.537545+00:00
-- url     : https://prove2.me/theorems/ccf143fb-3540-5b71-8ef6-f606dcd10b61
-- title:
--   Property (v) of Proposition 1, satisfied or violated for every kernel and selection
-- statement:
--   **Property (v) of Proposition 1, in the two forms Proposition 2 needs** (p. 22). `SlightAtBoth`: for every pair of garbling kernels $g_I$, $g_J$ and every surplus-maximizing selection at $q_I$ and at $q_J$, $\langle S',\pi'\rangle$ is slightly more informative than $\langle S,\pi\rangle$ (Definition 2) at both perceptions. `NotSlightAtBoth`: for every such choice it is not slightly more informative at both.
--
--   **Formalization Note.** Property (v) depends on the garbling kernel and the selections; Proposition 2's witnesses are required to satisfy or violate it uniformly in these choices, the strongest form.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Proposition 1 (v), p. 22 (PDF 22); used in Proposition 2

import Mathlib
import Definitions.hex_56.hex_4f.Def_StatDiscrimInfo_SlightlyMoreInformative

namespace StatDiscrimInfo

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

/-- Property **(v)** of Proposition 1 (arXiv:2508.20053v3, p. 22), in the form in which a tuple
*satisfies* it for Proposition 2: `⟨S',π'⟩` is slightly more informative than `⟨S,π⟩` (Definition 2)
at both `q_I` and `q_J`, for **every** garbling kernel (one for each perception) and **every**
surplus-maximizing selection. -/
def SlightAtBoth (A : Firm Θ) (qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (σ' : SignalStructure Θ S') : Prop :=
  ∀ (gI gJ : S → S' → ℝ) (âI âJ : S → Θ → ℝ) (âI' âJ' : S' → Θ → ℝ),
    IsGarbling σ' σ gI → IsGarbling σ' σ gJ →
    IsSelection A qI σ âI → IsSelection A qI σ' âI' →
    IsSelection A qJ σ âJ → IsSelection A qJ σ' âJ' →
    SlightlyMoreInformative gI âI âI' ∧ SlightlyMoreInformative gJ âJ âJ'

/-- Property **(v)** of Proposition 1 (p. 22), in the form in which a tuple *violates* it for
Proposition 2: for **every** pair of garbling kernels and **every** surplus-maximizing selection,
`⟨S',π'⟩` fails to be slightly more informative than `⟨S,π⟩` at `q_I` or at `q_J`. -/
def NotSlightAtBoth (A : Firm Θ) (qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (σ' : SignalStructure Θ S') : Prop :=
  ∀ (gI gJ : S → S' → ℝ) (âI âJ : S → Θ → ℝ) (âI' âJ' : S' → Θ → ℝ),
    IsGarbling σ' σ gI → IsGarbling σ' σ gJ →
    IsSelection A qI σ âI → IsSelection A qI σ' âI' →
    IsSelection A qJ σ âJ → IsSelection A qJ σ' âJ' →
    ¬ (SlightlyMoreInformative gI âI âI' ∧ SlightlyMoreInformative gJ âJ âJ')

end StatDiscrimInfo


