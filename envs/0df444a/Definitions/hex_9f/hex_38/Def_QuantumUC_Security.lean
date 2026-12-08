-- Prove2me | Definitions.hex_9f.hex_38.Def_QuantumUC_Security
-- name    : QuantumUC_Security
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:43.662017+00:00
-- url     : https://prove2.me/theorems/9f38d708-a530-5b36-b604-6dda0a54b05a
-- title:
--   Corruption, protocols, Definitions 3, 4, 5, 6, 11, 14, 17: quantum- and classical-UC emulation, dummy parties and the dummy adversary
-- statement:
--   * **Corruption party** $P^C_{id}$ (p. 12): measure $H_{class}$, parse $(id_{sender},id_{rcpt},m)$; if $id_{sender}=\texttt{adversary}$ write $m$, else $(id,\texttt{adversary},(id_{sender},id_{rcpt},m))$; $H_{quant}$ untouched. $N^C$ replaces the machines with identity in $C$ by corruption parties.
--   * A **protocol** has machines (none with identity `environment`, `adversary`) and a set of parties among their identities (p. 12).
--   * **Definition 3** for a corruption set $C$ (`StatEmulatesFor`): for every adversary `Adv` there is a simulator `Sim`, quantum-polynomial-time if `Adv` is, such that for every environment `Z` the networks $\pi^C\cup\{Adv,Z\}$ and $\rho^C\cup\{Sim,Z\}$ are indistinguishable. `StatQuantumUCEmulates π ρ`: this for every $C\subseteq parties_\pi$. **Definition 4** (`CompEmulatesFor`, `CompQuantumUCEmulates`): QPT adversaries, simulators and environments.
--   * **Dummy adversary** (Definition 11): on $(\texttt{environment},\texttt{adversary},m')$ write $m'$, otherwise $(\texttt{adversary},\texttt{environment},m)$; $H_{quant}$ forwarded.
--   * **Dummy party** (Definition 5) for $P$ and $F$; $\rho_F:=\{\tilde P:P\in parties_\pi\}\cup\{F\}$ and **Definition 6**: $\pi$ emulates $F$ iff $\pi$ emulates $\rho_F$. A functionality may behave differently depending on the corruption set (Definition 9), so it has a machine $F(C)$ for every $C$ and $\rho_F$ for $C$ contains $F(C)$.
--   * **Definition 14** (statistical classical-UC): classical adversaries, simulators (PPT if the adversary is) and environments. **Definition 17** (QPPT classical-UC): QPPT adversaries, simulators and environments.
--
--   **Formalization Note** In Definitions 3, 4, 14, 17 the simulator is chosen after the adversary and before the environment, and the negligible function may depend on adversary and environment. Dummy parties send nothing on a message Definition 5 does not cover.
-- source:
--   arXiv:0910.2912v1, Section 2, pp. 12-14; Section 3, pp. 17, 19

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Protocols, corruption, quantum- and classical-UC emulation (Sections 2-3, pp. 12-19)

Unruh, arXiv:0910.2912v1.

* Corruption party `P^C_id` (p. 12) and `N^C` (machines with identity in `C` replaced by `P^C_id`).
* Protocols (p. 12): a set of machines without the identities `environment`, `adversary`, with a
  set `parties_π ⊆ ids(π)`.
* Definition 3 (statistical quantum-UC), Definition 4 (computational), "in the case of"
  a corruption set `C` (used by Lemmas 22, 23, 25, Theorem 20) as `StatEmulatesFor C`.
* Dummy-party (Definition 5), ideal protocol `ρ_F` and Definition 6. Functionalities may depend on
  the set of corrupted parties (Definition 9 defines `F_ROT` differently when `A` is corrupted), so a
  functionality is an identity with a machine for every corruption set; `ρ_F` for the corruption set
  `C` contains `F(C)`.
* Dummy-adversary (Definition 11).
* Classical protocols, Definition 14 (statistical classical-UC), Definition 17 (QPPT classical-UC).
-/

namespace QuantumUC

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel IsDensity)

/-! ### Corruption parties (p. 12) -/

/-- The corruption party `P^C_id` (p. 12): measure `H_class`, parse `(id_sender, id_rcpt, m)`; if
`id_sender = adversary` initialize `H_class` with `m`, else with `(id, adversary, (id_sender, id_rcpt,
m))`; `H_quant` is not touched. (An unparsable content is replaced by `ε`: boundary convention.) -/
def corruptOp (id : Str) : MachineOp := fun _ =>
  classRewrite (fun x =>
    match parseMsg x with
    | some (s, r, m) => if s = adversary then m else msg id adversary (msg s r m)
    | none => [])

/-- `N^C`: every machine of `N` with identity in `C` replaced by the corruption party. -/
def corruptNet (N : Network) (C : Set Str) : Network :=
  fun id => if id ∈ C then (N id).map (fun _ => corruptOp id) else N id

/-! ### Protocols (p. 12) -/

/-- A protocol: its machines (by identity) and its set of parties. -/
structure Protocol where
  /-- The machine with identity `id`, if any. -/
  mach : Network
  /-- `parties_π`. -/
  parties : Set Str

/-- p. 12: a protocol has no machine with identity `environment` or `adversary`, its parties are
identities of its machines, and its machines are machines. -/
def IsProtocol (π : Protocol) : Prop :=
  π.mach environment = none ∧ π.mach adversary = none ∧
  (∀ p ∈ π.parties, (π.mach p).isSome) ∧ IsValidNet π.mach

/-- The network `π^C ∪ {Adv, Z}` (`Adv` at `adversary`, `Z` at `environment`). -/
def execNet (π : Protocol) (C : Set Str) (Adv Z : MachineOp) : Network :=
  fun id => if id = environment then some Z else if id = adversary then some Adv
    else corruptNet π.mach C id

/-- Every machine of the protocol is quantum-polynomial-time. -/
def IsQPTProtocol (π : Protocol) : Prop :=
  ∀ (id : Str) (M : MachineOp), π.mach id = some M → IsQPT M

/-- p. 17: a protocol is classical if all its machines are classical. -/
def IsClassicalProtocol (π : Protocol) : Prop :=
  ∀ (id : Str) (M : MachineOp), π.mach id = some M → IsClassicalMachine M

/-! ### Definitions 3 and 4 -/

/-- **Definition 3 for one corruption set `C`** ("in the case of corrupted `C`"): for every
adversary `Adv` there is a simulator `Sim` (quantum-polynomial-time if `Adv` is) such that for every
environment `Z`, `π^C ∪ {Adv, Z}` and `(ρ C)^C ∪ {Sim, Z}` are indistinguishable. The ideal protocol
may depend on `C` (functionalities that know the corruption set). -/
def StatEmulatesFor (C : Set Str) (π : Protocol) (ρ : Set Str → Protocol) : Prop :=
  ∀ Adv : MachineOp, IsMachine Adv →
    ∃ Sim : MachineOp, IsMachine Sim ∧ (IsQPT Adv → IsQPT Sim) ∧
      ∀ Z : MachineOp, IsMachine Z → Indist (execNet π C Adv Z) (execNet (ρ C) C Sim Z)

/-- **Definition 3** (statistical quantum-UC-security): `π` statistically quantum-UC-emulates `ρ`. -/
def StatQuantumUCEmulates (π ρ : Protocol) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → StatEmulatesFor C π (fun _ => ρ)

/-- **Definition 4 for one corruption set `C`**: for every QPT adversary there is a QPT simulator
such that for every QPT environment the networks are indistinguishable. -/
def CompEmulatesFor (C : Set Str) (π : Protocol) (ρ : Set Str → Protocol) : Prop :=
  ∀ Adv : MachineOp, IsMachine Adv → IsQPT Adv →
    ∃ Sim : MachineOp, IsMachine Sim ∧ IsQPT Sim ∧
      ∀ Z : MachineOp, IsMachine Z → IsQPT Z → Indist (execNet π C Adv Z) (execNet (ρ C) C Sim Z)

/-- **Definition 4** (computational quantum-UC-security). -/
def CompQuantumUCEmulates (π ρ : Protocol) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → CompEmulatesFor C π (fun _ => ρ)

/-! ### Dummy-adversary (Definition 11) -/

/-- **Definition 11**: measure `H_class` (outcome `m`); if `m = (environment, adversary, m')`
initialize `H_class` with `m'`, otherwise with `(adversary, environment, m)`; `H_quant` untouched. -/
def advDummy : MachineOp := fun _ =>
  classRewrite (fun x =>
    match parseMsg x with
    | some (s, r, m') => if s = environment ∧ r = adversary then m' else msg adversary environment x
    | none => msg adversary environment x)

/-! ### Dummy-parties, functionalities and `ρ_F` (Definitions 5 and 6) -/

/-- **Definition 5**: the dummy-party `P̃` for the party with identity `idP` and the functionality
with identity `idF`: on `(environment, idP, m)` send `(idP, idF, m)`; on `(idF, idP, m)` send
`(idP, environment, m)`; `H_quant` is forwarded. On any other content it sends nothing (`ε`;
boundary convention, the definition does not cover it). -/
def dummyParty (idP idF : Str) : MachineOp := fun _ =>
  classRewrite (fun x =>
    match parseMsg x with
    | some (s, r, m) =>
        if s = environment ∧ r = idP then msg idP idF m
        else if s = idF ∧ r = idP then msg idP environment m
        else []
    | none => [])

/-- An ideal functionality: its identity and its machine; the machine may depend on the set of
corrupted parties (Definition 9). -/
structure Functionality where
  /-- The identity `id_F`. -/
  id : Str
  /-- The machine of `F` when the parties in `C` are corrupted. -/
  op : Set Str → MachineOp

/-- `ρ_F := {P̃ : P ∈ parties_π} ∪ {F}` (Definition 6), with `F` in its behaviour for the
corruption set `C`; its parties are those of `π`. -/
def idealProto (π : Protocol) (F : Functionality) (C : Set Str) : Protocol where
  mach := fun id => if id ∈ π.parties then some (dummyParty id F.id)
    else if id = F.id then some (F.op C) else none
  parties := π.parties

/-- **Definition 6** (statistical): `π` statistically quantum-UC-emulates `F`. -/
def StatQuantumUCEmulatesF (π : Protocol) (F : Functionality) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → StatEmulatesFor C π (idealProto π F)

/-- **Definition 6** (computational). -/
def CompQuantumUCEmulatesF (π : Protocol) (F : Functionality) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → CompEmulatesFor C π (idealProto π F)

/-! ### Definition 14 (statistical classical-UC) and Definition 17 (QPPT classical-UC) -/

/-- **Definition 14 for one corruption set**: for every classical adversary there is a classical
simulator (PPT if the adversary is) such that for every classical environment the networks are
indistinguishable. -/
def StatClassicalEmulatesFor (C : Set Str) (π : Protocol) (ρ : Set Str → Protocol) : Prop :=
  ∀ Adv : MachineOp, IsMachine Adv → IsClassicalMachine Adv →
    ∃ Sim : MachineOp, IsMachine Sim ∧ IsClassicalMachine Sim ∧ (IsPPT Adv → IsPPT Sim) ∧
      ∀ Z : MachineOp, IsMachine Z → IsClassicalMachine Z →
        Indist (execNet π C Adv Z) (execNet (ρ C) C Sim Z)

/-- **Definition 14**: `π` statistically classical-UC-emulates `ρ`. -/
def StatClassicalUCEmulates (π ρ : Protocol) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → StatClassicalEmulatesFor C π (fun _ => ρ)

/-- Definitions 14 and 6: `π` statistically classical-UC-emulates the functionality `F`. -/
def StatClassicalUCEmulatesF (π : Protocol) (F : Functionality) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties → StatClassicalEmulatesFor C π (idealProto π F)

/-- **Definition 17** (QPPT classical-UC security): for every QPPT adversary there is a QPPT
simulator such that for every QPPT environment the networks are indistinguishable. -/
def QPPTClassicalUCEmulates (π ρ : Protocol) : Prop :=
  ∀ C : Set Str, C ⊆ π.parties →
    ∀ Adv : MachineOp, IsMachine Adv → IsQPPTAt adversary Adv →
      ∃ Sim : MachineOp, IsMachine Sim ∧ IsQPPTAt adversary Sim ∧
        ∀ Z : MachineOp, IsMachine Z → IsQPPTAt environment Z →
          Indist (execNet π C Adv Z) (execNet ρ C Sim Z)

end QuantumUC


