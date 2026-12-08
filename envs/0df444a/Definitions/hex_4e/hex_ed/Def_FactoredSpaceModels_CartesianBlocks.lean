-- Prove2me | Definitions.hex_4e.hex_ed.Def_FactoredSpaceModels_CartesianBlocks
-- name    : FactoredSpaceModels_CartesianBlocks
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:47:52.793907+00:00
-- url     : https://prove2.me/theorems/4eed26ac-4c99-5f92-8cf9-68ceea17b450
-- title:
--   Relevant Cartesian blocks
-- statement:
--   Let $C$ be an event in a factored space $\Omega=\prod_{i\in I}\Omega_i$ with finite index set $I$ and background variables $U$. For $i\in I$, the **Cartesian block** of $C$ containing $i$ is the intersection of all $J\subseteq I$ that contain $i$ and disintegrate $C$.
--
--   For a random variable $X$ on $\Omega$, a block $B$ is **relevant to $X$ given $C$** if there exist $\omega,\omega'\in C$ such that $U_{I\setminus B}(\omega)=U_{I\setminus B}(\omega')$ and $X(\omega)\ne X(\omega')$.
-- source:
--   factored-space-models commit 04f4b1c66130f406d7aa9233e9b5dbe28ee865ea, lean/FactoredSpaceModels/HistoryBlocks.lean, HistoryCharacterization.cartesianBlock and HistoryCharacterization.BlockRelevant

import Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core

namespace FactoredSpaceModels.HistoryCharacterization

open Classical Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}

noncomputable def cartesianBlock (C : Set Ω) (i : I) : Finset I :=
  univ.filter (fun j => ∀ J : Finset I, Disintegrates J C → i ∈ J → j ∈ J)

def BlockRelevant {α : Type*} (X : Ω → α)
    (C : Set Ω) (B : Finset I) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, (∀ i, i ∉ B → a i = b i) ∧ X a ≠ X b

end FactoredSpaceModels.HistoryCharacterization


