-- Prove2me | Definitions.hex_3d.hex_0e.Def_SPGT_S58f
-- name    : SPGT_S58f
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:35.532521+00:00
-- url     : https://prove2.me/theorems/3d0ed67f-084d-4b34-8efb-a4df5a8b68c8
-- title:
--   Rung replacement notions (CRST 7.5)
-- statement:
--   Auxiliary notions for CRST 7.5 (rung replacement). Let $L(H)$ be an appearance of a 3-connected graph $J$ in $G$, given by rungs $R_{uv}$ (the paths $L(B_{uv})$), and let $N_v=\delta_H(v)$.
--
--   1. **Track paths.** For a track $T=t_0t_1\cdots t_m$ of $J$, $\mathrm{trackPath}(T)$ is the concatenation $R_{t_0t_1}R_{t_1t_2}\cdots R_{t_{m-1}t_m}$, the path of $L(H)$ formed by the edges of the corresponding track of $H$.
--   2. **Dominant vertices.** For an edge $c_1c_2$ of $J$, a vertex $y$ is $B_{c_1c_2}$-dominant if it is nonadjacent to at most one vertex of $N_{c_1}$ and to at most one vertex of $N_{c_2}$.
--   3. **Maximal dominant sets.** $Y$ is a maximal anticonnected set of $B_{c_1c_2}$-dominant vertices.
--   4. **The sets of the proof of 7.5.** With $X$ the set of $Y$-complete vertices, $X_1=X\cap(N_{c_1}\cup N_{c_2})$ and $X_0=X\setminus V(L(H))$: the separator $X_0\cup X_1\cup Y$, and the sides
--   $$S=V(R_{c_1c_2})\setminus X_1,\qquad T=\bigl(V(L(H))\setminus V(R_{c_1c_2})\bigr)\setminus X_1 .$$
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, p. 94 (proof of 7.5)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

namespace SPGT.S58

open StrongPerfectGraph.Main

/-- The path of `L(H)` corresponding to a track `T = t₀ t₁ … t_m` of `J`: the concatenation of the
rungs `R t₀ t₁, R t₁ t₂, …, R t_{m-1} t_m`. -/
def trackPath {W V : Type*} (R : W → W → List V) (T : List W) : List V :=
  (T.zip T.tail).flatMap (fun e => R e.1 e.2)

/-- `y` is `B_{c₁c₂}`-dominant with respect to the appearance `R` (CRST p. 94): `y` is nonadjacent
to at most one vertex of `N_{c₁}` and to at most one vertex of `N_{c₂}`. -/
def IsDominant {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (c₁ c₂ : W) (y : V) : Prop :=
  {x | x ∈ appN J R c₁ ∧ ¬ G.Adj y x}.ncard ≤ 1 ∧ {x | x ∈ appN J R c₂ ∧ ¬ G.Adj y x}.ncard ≤ 1

/-- `Y` is a maximal anticonnected set of `B_{c₁c₂}`-dominant vertices (CRST p. 94). -/
def IsMaxDomSet {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (c₁ c₂ : W) (Y : Set V) : Prop :=
  IsConnectedSet Gᶜ Y ∧ (∀ y ∈ Y, IsDominant J G R c₁ c₂ y) ∧
    ∀ Y' : Set V, Y ⊆ Y' → IsConnectedSet Gᶜ Y' → (∀ y ∈ Y', IsDominant J G R c₁ c₂ y) → Y' ⊆ Y

/-- The separator `X₀ ∪ X₁ ∪ Y` of CRST 7.5 (p. 94): `Y` together with the `Y`-complete vertices
that are outside `L(H)` (`X₀`) or lie in `N_{c₁} ∪ N_{c₂}` (`X₁`). -/
def sepSet {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (c₁ c₂ : W) (Y : Set V) : Set V :=
  Y ∪ {v | IsCompleteTo G v Y ∧ (v ∉ appVerts J R ∨ v ∈ appN J R c₁ ∨ v ∈ appN J R c₂)}

/-- The set `S = V(R_{c₁c₂}) \ X₁` of CRST 7.5. -/
def sideS {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (c₁ c₂ : W) (Y : Set V) : Set V :=
  {v | v ∈ R c₁ c₂ ∧ v ∉ sepSet J G R c₁ c₂ Y}

/-- The set `T = (V(L(H)) \ V(R_{c₁c₂})) \ X₁` of CRST 7.5. -/
def sideT {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (c₁ c₂ : W) (Y : Set V) : Set V :=
  {v | v ∈ appVerts J R ∧ v ∉ R c₁ c₂ ∧ v ∉ sepSet J G R c₁ c₂ Y}

end SPGT.S58


