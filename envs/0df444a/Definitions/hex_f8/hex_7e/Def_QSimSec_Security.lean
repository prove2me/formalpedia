-- Prove2me | Definitions.hex_f8.hex_7e.Def_QSimSec_Security
-- name    : QSimSec_Security
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:51.142477+00:00
-- url     : https://prove2.me/theorems/f87e4163-42aa-50a4-8220-645ba5a31bb0
-- title:
--   Structures, forbidden ports, configurations, the four security relations, composability and composition
-- statement:
--   * **Definition 7.** $(\hat M,S)$ is a structure if $\hat M$ is a collection of simple machines and $S\subseteq\mathrm{free}([\hat M])$.
--   * **Definition 8.** $\mathrm{forb}(\hat M,S)=\mathrm{ports}(\hat M)\cup(\mathrm{free}([\hat M])\setminus S)^c$.
--   * **Definition 9.** $(\hat M,S,H,A)\in\mathrm{Conf}(\hat M,S)$ if $\mathrm{Ports}_H\cap\mathrm{forb}(\hat M,S)=\emptyset$ and $[\hat M\cup\{H,A\}]$ is a closed collection. It is in $\mathrm{Conf}^{\hat M_2}(\hat M_1,S)$ (suitable) if moreover $\mathrm{Ports}_H\cap\mathrm{forb}(\hat M_2,S)=\emptyset$.
--   * **Definition 12.** $\mathrm{view}_{conf,k}(H)=\mathrm{view}_{\hat M\cup\{H,A\},k}(H)$.
--   * **Definition 13.** $(\hat M_1,S)\ge^{\mathrm{perf}}_{\mathrm{sec}}(\hat M_2,S)$ if for every suitable configuration $(\hat M_1,S,H,A_{\mathrm{real}})\in\mathrm{Conf}^{\hat M_2}(\hat M_1,S)$ there is $A_{\mathrm{sim}}$ with $(\hat M_2,S,H,A_{\mathrm{sim}})\in\mathrm{Conf}(\hat M_2,S)$ and the views of $H$ perfectly indistinguishable; $\ge^{\mathrm{SMALL}}_{\mathrm{sec}}$ likewise with statistical indistinguishability for $\mathrm{SMALL}$. The **universal** versions choose $A_{\mathrm{sim}}$ from $A_{\mathrm{real}}$ before $H$: $\forall A_{\mathrm{real}}\,\exists A_{\mathrm{sim}}\,\forall H$, whenever the real configuration is suitable, the ideal one is a configuration and the views are indistinguishable.
--   * **Definition 16 ($n=2$).** $(\hat M_1,S_1)$, $(\hat M_2,S_2)$ are composable if no port of $\hat M_i$ lies in $\mathrm{forb}(\hat M_j,S_j)$ for $i\ne j$ and $S_1\cap\mathrm{free}([\hat M_2])=S_2\cap\mathrm{free}([\hat M_1])$. Their composition is $(\hat M_1\cup\hat M_2,S)$ with $S=(S_1\cup S_2)\cap\mathrm{free}([\hat M_1\cup\hat M_2])$ (`composeServ`).
--
--   **Formalization Note** The relations are defined for any pair of machine sets with a common $S$; the theorems assume that they are structures. Typos corrected: "$\mathrm{Ports}_H\cup\mathrm{forb}$" is read as $\cap$ ("without forbidden ports"); "$\mathrm{Conf}^{\hat M_2}(\hat M,S)$" is $\mathrm{Conf}^{\hat M_2}(\hat M_1,S)$; "as secure as $(\hat M_1,S)$" is "as secure as $(\hat M_2,S)$". Definition 16's second condition is formalized as printed.
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Definitions 7-9 (p. 33), Definition 12 (p. 35), Definition 13 (p. 35), Definition 16 (p. 38)

import Mathlib
import Definitions.hex_c4.hex_be.Def_QSimSec_Network

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

open Classical

/-!
# Structures, configurations, security and composition (Definitions 7-9, 13, 16)

D. Unruh, *Simulatable Security for Quantum Protocols*, arXiv:quant-ph/0409125v2, Section 3
(pp. 32-35) and Definition 16 (p. 38).

* Definition 7: a structure `(M̂, S)`: `M̂` a collection of simple machines, `S ⊆ free([M̂])`.
* Definition 8: `forb(M̂, S) = ports(M̂) ∪ (free([M̂]) \ S)ᶜ` (element-wise low-level complement).
* Definition 9: configurations `Conf(M̂, S)`: `H` has no forbidden port, `[M̂ ∪ {H, A}]` is a
  closed collection; suitable configurations `Conf^{M̂₂}(M̂₁, S)`: in addition `H` has no port of
  `forb(M̂₂, S)`.
* Definition 12: `view_{conf,k}(H) = view_{M̂ ∪ {H, A}, k}(H)`.
* Definition 13: perfect, strict statistical (for a class `SMALL`), universal perfect and
  universal strict statistical security of `(M̂₁, S)` relative to `(M̂₂, S)` (same service ports).
  In the universal versions the simulator `A_sim` is chosen before the honest user `H`.
* Definition 16 (two structures): composability and the composition
  `(M̂₁, S₁) ∥ (M̂₂, S₂) = (M̂₁ ∪ M̂₂, (S₁ ∪ S₂) ∩ free([M̂₁ ∪ M̂₂]))`.
-/

variable {σ : Setup}

/-- Definition 7: `(M̂, S)` is a structure: `M̂` is a collection of simple machines and
`S ⊆ free([M̂])`. -/
def IsStructure (M : Set (Machine σ)) (S : Set (Port σ)) : Prop :=
  IsCollection M ∧ (∀ m ∈ M, IsSimple m) ∧ S ⊆ free (completion M)

/-- Definition 8: the forbidden ports `forb(M̂, S) = ports(M̂) ∪ (free([M̂]) \ S)ᶜ`. -/
def forb (M : Set (Machine σ)) (S : Set (Port σ)) : Set (Port σ) :=
  portsOf M ∪ Port.comp '' (free (completion M) \ S)

/-- Definition 9: `(M̂, S, H, A) ∈ Conf(M̂, S)`: `Ports_H ∩ forb(M̂, S) = ∅` and
`[M̂ ∪ {H, A}]` is a closed collection. -/
def IsConf (M : Set (Machine σ)) (S : Set (Port σ)) (H A : Machine σ) : Prop :=
  (∀ p ∈ H.ports, p ∉ forb M S) ∧ IsClosed (M ∪ {H, A})

/-- Definition 9: `(M̂₁, S, H, A) ∈ Conf^{M̂₂}(M̂₁, S)` (suitable configurations): a configuration
of `(M̂₁, S)` with `Ports_H ∩ forb(M̂₂, S) = ∅`. -/
def IsSuitableConf (M₁ M₂ : Set (Machine σ)) (S : Set (Port σ)) (H A : Machine σ) : Prop :=
  IsConf M₁ S H A ∧ ∀ p ∈ H.ports, p ∉ forb M₂ S

/-- Definition 12: `view_{conf,k}(H)` for `conf = (M̂, S, H, A)`. -/
def viewConf (M : Set (Machine σ)) (H A : Machine σ) (k : ℕ+) : SeqDist (Record σ) :=
  viewDist (M ∪ {H, A}) k H

/-- Definition 13: `(M̂₁, S) ≥_sec^perf (M̂₂, S)`. -/
def SecPerf (M₁ M₂ : Set (Machine σ)) (S : Set (Port σ)) : Prop :=
  ∀ H A_real : Machine σ, IsSuitableConf M₁ M₂ S H A_real →
    ∃ A_sim : Machine σ, IsConf M₂ S H A_sim ∧
      PerfIndist (viewConf M₁ H A_real) (viewConf M₂ H A_sim)

/-- Definition 13: `(M̂₁, S) ≥_sec^SMALL (M̂₂, S)` (strict statistical security). -/
def SecStat (SMALL : Set (ℕ+ → ℝ≥0)) (M₁ M₂ : Set (Machine σ)) (S : Set (Port σ)) : Prop :=
  ∀ H A_real : Machine σ, IsSuitableConf M₁ M₂ S H A_real →
    ∃ A_sim : Machine σ, IsConf M₂ S H A_sim ∧
      StatIndist SMALL (viewConf M₁ H A_real) (viewConf M₂ H A_sim)

/-- Definition 13, universal perfect security: `A_sim` depends only on `M̂₁, S, A_real`. -/
def SecPerfUniv (M₁ M₂ : Set (Machine σ)) (S : Set (Port σ)) : Prop :=
  ∀ A_real : Machine σ, ∃ A_sim : Machine σ, ∀ H : Machine σ,
    IsSuitableConf M₁ M₂ S H A_real →
      IsConf M₂ S H A_sim ∧ PerfIndist (viewConf M₁ H A_real) (viewConf M₂ H A_sim)

/-- Definition 13, universal strict statistical security. -/
def SecStatUniv (SMALL : Set (ℕ+ → ℝ≥0)) (M₁ M₂ : Set (Machine σ)) (S : Set (Port σ)) : Prop :=
  ∀ A_real : Machine σ, ∃ A_sim : Machine σ, ∀ H : Machine σ,
    IsSuitableConf M₁ M₂ S H A_real →
      IsConf M₂ S H A_sim ∧ StatIndist SMALL (viewConf M₁ H A_real) (viewConf M₂ H A_sim)

/-- Definition 16 (`n = 2`): `(M̂₁, S₁)` and `(M̂₂, S₂)` are composable: no port of `M̂ᵢ` is in
`forb(M̂ⱼ, Sⱼ)` for `i ≠ j`, and `S₁ ∩ free([M̂₂]) = S₂ ∩ free([M̂₁])`. -/
def Composable (M₁ : Set (Machine σ)) (S₁ : Set (Port σ)) (M₂ : Set (Machine σ))
    (S₂ : Set (Port σ)) : Prop :=
  (∀ p ∈ portsOf M₁, p ∉ forb M₂ S₂) ∧ (∀ p ∈ portsOf M₂, p ∉ forb M₁ S₁) ∧
    S₁ ∩ free (completion M₂) = S₂ ∩ free (completion M₁)

/-- Definition 16: the service ports `S = (S₁ ∪ S₂) ∩ free([M̂₁ ∪ M̂₂])` of the composition
`(M̂₁, S₁) ∥ (M̂₂, S₂) = (M̂₁ ∪ M̂₂, S)`. -/
def composeServ (M₁ : Set (Machine σ)) (S₁ : Set (Port σ)) (M₂ : Set (Machine σ))
    (S₂ : Set (Port σ)) : Set (Port σ) :=
  (S₁ ∪ S₂) ∩ free (completion (M₁ ∪ M₂))

end QSimSec


