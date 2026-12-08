-- Prove2me | Definitions.hex_32.hex_a3.Def_QSimSec_Combination
-- name    : QSimSec_Combination
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:48.595468+00:00
-- url     : https://prove2.me/theorems/32a3b571-81d0-5ac8-ada7-e0b3ce8d764c
-- title:
--   Canonisation (printed and corrected), combination $\mathrm{Comb}(M_1,M_2)$ and the extracted views
-- statement:
--   * **Definition 14.** $\tilde\Delta_M$ is the measurement process on $H_M$: measure the classical state $s$; measure which in-ports are nonempty; prepare $|\varepsilon\rangle$ in every in-port $p$ with $l(s,p)=0$; if $s\notin\mathrm{Fin}_M$ and some in-port was nonempty, apply $\Delta_M$. The canonisation $\tilde M$ (`canon`) replaces $\Delta_M$ by $\tilde\Delta_M$.
--   * **Corrected canonisation** (`canonCorr`): the length function becomes $\tilde l(c,p)=0$ for $c\in\mathrm{Fin}_M$ and $l_M(c,p)$ otherwise, and $\tilde\Delta$ is built from $\tilde l$.
--   * **Definition 15.** For a canonisation `can`, $\mathrm{Comb}(M_1,M_2)$ has name $\mathrm{name}_1\mathrm{name}_2$, the ports of $\tilde M_1$ followed by those of $\tilde M_2$, $\mathrm{CPorts}_1\cup\mathrm{CPorts}_2$, quantum and classical states the pairs (encoded by the setup's pairing), $\Delta_C=\tilde\Delta_1\otimes\tilde\Delta_2$ on $H_{\tilde M_1}\otimes H_{\tilde M_2}$, length function $\tilde l_i(c_i,p)$ for $p\in\mathrm{Ports}_i$, and $\mathrm{Fin}_C=\mathrm{Fin}_1\times\mathrm{Fin}_2$. `comb` uses the corrected canonisation, `combPrinted` the printed one.
--   * **Extraction (Lemma 2).** A record $(\mathrm{name},(s_1,s_2),(I_1,I_2),(s_1',s_2'),(O_1,O_2),P)$ of the combination becomes $(\mathrm{name}_{M_1},s_1,I_1,s_1',O_1,P)$ if $P\cap\mathrm{Ports}_{M_1}\ne\emptyset$ and is deleted otherwise (`extract₁`; `extract₂` for $M_2$).
--
--   **Formalization Note** The corrected canonisation is what the proof of Lemma 2 uses on p. 43 ("$l(s,p)=0$ for all in-ports of $\tilde M_1$ (since $\tilde M_1$ was canonised)"); with the printed one, Lemma 2 fails (see the Lemma 2 item). The printed "$\Delta_C:=\Delta_{M_1}\otimes\Delta_{\tilde M_2}$" is read as $\tilde\Delta_1\otimes\tilde\Delta_2$ (Steps 8′, 8″ of Appendix A.1, p. 43) and the extracted "$O_1'$" as $O_1$. In $I_1$, $O_1$ the ports of $M_2$ are reset to $\varepsilon$. $\Delta_C$ acts on $H_{\tilde M_1}\otimes H_{\tilde M_2}$ through the pair encoding; basis labels of $H_{\mathrm{Comb}}$ that encode no pair get amplitude $0$, so $\Delta_C$ is a trace-preserving superoperator on $\mathbb C^{\mathrm{QStates}_C}\otimes\mathbb C^{\mathrm{CStates}_C}\otimes\mathbb C^{I}\otimes\mathbb C^{O}$.
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Definition 14 (p. 36), Definition 15 (p. 37), Lemma 2 (pp. 37-38), Appendix A.1 (pp. 41-45)

import Mathlib
import Definitions.hex_c4.hex_be.Def_QSimSec_Network

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

open Classical

/-!
# Canonisation and combination (Definitions 14, 15; Lemma 2's extraction)

D. Unruh, *Simulatable Security for Quantum Protocols*, arXiv:quant-ph/0409125v2, Section 4.1
(pp. 36-38) and Appendix A.1 (pp. 41-45).

* Definition 14: `Δ̃_M` is the measurement process on `H_M`: measure the classical state `s`;
  for each in-port measure whether it is empty; prepare `|ε⟩` in every in-port `p` with
  `l(s, p) = 0`; if `s ∉ Fin_M` and at least one in-port was nonempty, apply `Δ_M`.
  `canon M` (printed) replaces `Δ_M` by `Δ̃_M` and keeps `l_M`.
* `canonCorr M` (corrected canonisation): in addition the length function becomes
  `l̃(c, p) = 0` for `c ∈ Fin_M` and `l_M(c, p)` otherwise, and `Δ̃` is built from `l̃`. This is
  the property of a canonised machine that the proof of Lemma 2 uses (p. 43: "`l(s, p) = 0` for
  all in-ports of `M̃₁` (since `M̃₁` was canonised)").
* Definition 15: `combWith can M₁ M₂` is the combination built from the canonisation `can`:
  name `name₁ name₂`, ports `Ports₁` followed by `Ports₂`, the union of the classical ports,
  states pairs of states (encoded by the setup's pairing), `Δ_C = Δ̃₁ ⊗ Δ̃₂`, length function
  `l̃ᵢ(cᵢ, p)` for `p ∈ Portsᵢ`, `Fin_C = Fiñ₁ × Fiñ₂`. `comb` uses the corrected canonisation,
  `combPrinted` the printed one.
* Lemma 2: `extract₁`, `extract₂` map a record `(name, (s₁, s₂), (I₁, I₂), (s₁', s₂'), (O₁, O₂), P)`
  of the combination to `(name_{Mᵢ}, sᵢ, Iᵢ, sᵢ', Oᵢ, P)` if `P ∩ Ports_{Mᵢ} ≠ ∅` and delete it
  otherwise.
-/

variable {σ : Setup}

/-- Step 5 of `Δ̃` on `H_M`: prepare `|ε⟩` in every in-port `p` with `l(s, p) = 0`. -/
def eraseLocal (M : Machine σ) (l : Word σ → Port σ → LenVal) (s : Word σ)
    (ρ : Kernel (LB σ M.ports)) : Kernel (LB σ M.ports) :=
  M.ports.attach.foldl (fun τ p =>
    if p.1.dir = .inn ∧ l s p.1 = .zero then prepK (lbPort p.1 p.2) [] τ else τ) ρ

/-- Definition 14: the superoperator `Δ̃_M` built from the length function `l`. -/
def canonDelta (M : Machine σ) (l : Word σ → Port σ → LenVal) (ρ : Kernel (LB σ M.ports)) :
    Kernel (LB σ M.ports) :=
  measureThen (fun x : LB σ M.ports => x.2.1) (fun s ρs =>
    measureThen (fun x : LB σ M.ports => {p : Port σ | ∃ h : p ∈ M.ports, p.dir = .inn ∧ x.2.2 ⟨p, h⟩ ≠ []})
      (fun E ρE =>
        if s ∉ M.fin ∧ E.Nonempty then M.Δ (eraseLocal M l s ρE) else eraseLocal M l s ρE) ρs) ρ

/-- Definition 14 (as printed): the canonisation
`M̃ = (name_M, Ports_M, CPorts_M, QStates_M, CStates_M, Δ̃_M, l_M, Fin_M)`. -/
def canon (M : Machine σ) : Machine σ :=
  { M with Δ := canonDelta M M.len }

/-- The length function of the corrected canonisation: `0` at final states. -/
def lenCorr (M : Machine σ) : Word σ → Port σ → LenVal :=
  fun c p => if c ∈ M.fin then .zero else M.len c p

/-- The corrected canonisation: `l̃(c, p) = 0` for `c ∈ Fin_M`, `l̃ = l_M` otherwise, and `Δ̃`
built from `l̃`. -/
def canonCorr (M : Machine σ) : Machine σ :=
  { M with Δ := canonDelta M (lenCorr M), len := lenCorr M }

/-- Split a basis label of `H_{Comb}` into the labels of `H_{M̃₁}` and `H_{M̃₂}`. -/
def splitLB {ps₁ ps₂ : List (Port σ)} (x : LB σ (ps₁ ++ ps₂)) : LB σ ps₁ × LB σ ps₂ :=
  (((σ.unpair x.1).1, (σ.unpair x.2.1).1, fun p => x.2.2 ⟨p.1, List.mem_append_left _ p.2⟩),
   ((σ.unpair x.1).2, (σ.unpair x.2.1).2, fun p => x.2.2 ⟨p.1, List.mem_append_right _ p.2⟩))

/-- Join basis labels of `H_{M̃₁}` and `H_{M̃₂}` into one of `H_{Comb}`. -/
def joinLB {ps₁ ps₂ : List (Port σ)} (a : LB σ ps₁) (b : LB σ ps₂) : LB σ (ps₁ ++ ps₂) :=
  (σ.pair a.1 b.1, σ.pair a.2.1 b.2.1, fun p =>
    if h : p.1 ∈ ps₁ then a.2.2 ⟨p.1, h⟩ else if h₂ : p.1 ∈ ps₂ then b.2.2 ⟨p.1, h₂⟩ else [])

/-- Definition 15: `Δ_C = Δ̃₁ ⊗ Δ̃₂` on `H_{Comb} ≅ H_{M̃₁} ⊗ H_{M̃₂}`, transported along the
pair encoding: the output lives on the basis labels of the form `joinLB a b` (labels that encode no
pair of states get amplitude `0`). -/
def combDelta (N₁ N₂ : Machine σ) (ρ : Kernel (LB σ (N₁.ports ++ N₂.ports))) :
    Kernel (LB σ (N₁.ports ++ N₂.ports)) :=
  fun x y =>
    if joinLB (splitLB x).1 (splitLB x).2 = x ∧ joinLB (splitLB y).1 (splitLB y).2 = y then
      tensorK N₁.Δ N₂.Δ (fun a b => ρ (joinLB a.1 a.2) (joinLB b.1 b.2)) (splitLB x) (splitLB y)
    else 0

/-- Definition 15: the combination built from the canonisation `can`. -/
def combWith (can : Machine σ → Machine σ) (M₁ M₂ : Machine σ) : Machine σ :=
  let N₁ := can M₁
  let N₂ := can M₂
  { name := N₁.name ++ N₂.name
    ports := N₁.ports ++ N₂.ports
    cports := N₁.cports ∪ N₂.cports
    qstates := Set.image2 σ.pair N₁.qstates N₂.qstates
    cstates := Set.image2 σ.pair N₁.cstates N₂.cstates
    Δ := combDelta N₁ N₂
    len := fun c p => if p ∈ N₁.ports then N₁.len (σ.unpair c).1 p else N₂.len (σ.unpair c).2 p
    fin := Set.image2 σ.pair N₁.fin N₂.fin }

/-- Definition 15 with the corrected canonisation (used in Lemma 2). -/
def comb (M₁ M₂ : Machine σ) : Machine σ := combWith canonCorr M₁ M₂

/-- Definition 15 as printed (with the printed canonisation). -/
def combPrinted (M₁ M₂ : Machine σ) : Machine σ := combWith canon M₁ M₂

/-- Lemma 2: the view of `M₁` extracted from a record of `Comb(M₁, M₂)`. -/
def extract₁ (M₁ : Machine σ) (r : Record σ) : Option (Record σ) :=
  if ∃ p ∈ r.P, p ∈ M₁.ports then
    some ⟨M₁.name, (σ.unpair r.s).1, fun p => if p ∈ M₁.ports then r.I p else [],
      (σ.unpair r.s').1, fun p => if p ∈ M₁.ports then r.O p else [], r.P⟩
  else none

/-- Lemma 2: the view of `M₂` extracted from a record of `Comb(M₁, M₂)`. -/
def extract₂ (M₂ : Machine σ) (r : Record σ) : Option (Record σ) :=
  if ∃ p ∈ r.P, p ∈ M₂.ports then
    some ⟨M₂.name, (σ.unpair r.s).2, fun p => if p ∈ M₂.ports then r.I p else [],
      (σ.unpair r.s').2, fun p => if p ∈ M₂.ports then r.O p else [], r.P⟩
  else none

end QSimSec


