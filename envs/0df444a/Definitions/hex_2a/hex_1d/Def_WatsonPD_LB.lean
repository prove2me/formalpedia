-- Prove2me | Definitions.hex_2a.hex_1d.Def_WatsonPD_LB
-- name    : WatsonPD_LB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:14:58.428395+00:00
-- url     : https://prove2.me/theorems/2a1db790-5e01-4940-b306-7df6773a8afd
-- title:
--   Vocabulary for the §4 lower bound (slices, flips, density, iteration invariant)
-- statement:
--   Vocabulary for the communication lower bound of §4 of Watson's paper (N·BPP lower bound for $F=f\circ g^n$), built on the mission's definitions of protocols, gadget rectangles $S^m$, slices $R_z$ and structures $(a,b,c)$.
--
--   1. **Multi-slices.** For a rectangle $R\subseteq S^m$ and a finite set $Z\subseteq\{0,1\}^m$, $R_Z=\bigcup_{z\in Z}R_z$ is the set of points of $R$ whose gadget output lies in $Z$ (`multiSlice`).
--   2. **Flips.** For $z\in\{0,1\}^m$ and a set $I$ of coordinates, $z^I$ is $z$ with the bits indexed by $I$ flipped (`flipSet`).
--   3. **Structures.** `freeSet s` is the set of unassigned blocks of a structure $s=(a,b,c)$; `Extends s s'` says that every block assigned by $s$ is assigned identically (same $a_i,b_i,c_i$) by $s'$; `emptyStructure` assigns nothing.
--   4. **Block-wise density** ([GLMWZ16, Def. 11]). A finite set $A$ of block inputs is $\theta$-dense on coordinates $F$ (`BlockDense`) if for every nonempty $T\subseteq F$ and every value $u$, at most a $2^{-\theta h|T|}$ fraction of $A$ agrees with $u$ on the blocks in $T$. `SliceDense θ Q s z` states the same for both marginals of the uniform distribution on the slice $Q_z$, on the free blocks of $s$.
--   5. **Approximating protocols.** `errCount P F' T` counts the points of $T$ where the deterministic protocol $P$ disagrees with the total function $F'$. `GoodApprox d F' V ε` says: for any two finite sets $T_1,T_2$ of inputs in $V$ there is a deterministic protocol of depth $\le d$ erring on at most $2\varepsilon|T_i|$ points of each $T_i$ (the averaging consequence of an $\varepsilon$-error randomized protocol for $F'$ on $V$).
--   6. **The iteration.** `zeroOne n` is $1^{n/2}0^{n/2}$; `rightFree s` is the set of free blocks $j\ge n/2$; `flipJ z s` $=\{z^{\{j\}}: j\in$ `rightFree s`$\}$; `ValidSet n` is the set of valid inputs of the lifted function $F_n$. For $n=r^2$, `IterInv r d F' t z s R k` is the invariant of the iterative phase: $|z_\to|=0$, $|z_\leftarrow|+rt=n/2$, $z$ agrees with $c$, $R$ is $(a,b,c)$-balanced, $|R_z|\ge2^{-k}|S^{a,b}_z|$, $|F'^{-1}(1)\cap R_{zJ}|\ge0.7|R_{zJ}|$, and the potential bound $k+w/2\le 2d^2+d+12+t(d+13)$ where $w$ is the width of $s$.
--
--   **Formalization Note** All counts are cardinalities of finite sets cast to $\mathbb R$; exponents are real powers of 2.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §2.2 (pp. 7) and §4 (pp. 10-14); GLMWZ16 (Rectangles are nonnegative juntas) Def. 11

import Definitions.hex_a8.hex_58.Def_WatsonPseudodeterminism_MASeparation_Structures
import Definitions.hex_8d.hex_df.Def_WatsonPseudodeterminism_MASeparation_SeparatingFunction

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- `R_Z`: the points of `R` whose gadget output lies in the set `Z`. -/
noncomputable def multiSlice {h m : ℕ} (R : GadgetRectangle h m) (Z : Finset (Fin m → Bool)) :
    Finset (BlockInput h m × BlockInput h m) := by
  classical
  exact (rectPoints R).filter (fun xy => gadgetPower xy.1 xy.2 ∈ Z)

/-- `z^I`: the string `z` with the coordinates in `I` flipped. -/
def flipSet {m : ℕ} (z : Fin m → Bool) (I : Finset (Fin m)) : Fin m → Bool :=
  fun i => if i ∈ I then !z i else z i

/-- The free (unassigned) coordinates of a structure. -/
noncomputable def freeSet {h m : ℕ} (s : GadgetStructure h m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => s.c i = none)

/-- `s'` extends `s`: every block assigned by `s` is assigned identically by `s'`. -/
def Extends {h m : ℕ} (s s' : GadgetStructure h m) : Prop :=
  ∀ i, s.c i ≠ none → s'.a i = s.a i ∧ s'.b i = s.b i ∧ s'.c i = s.c i

/-- The structure assigning nothing. -/
def emptyStructure (h m : ℕ) : GadgetStructure h m where
  a := fun _ => none
  b := fun _ => none
  c := fun _ => none
  consistent := fun _ => Or.inl ⟨rfl, rfl, rfl⟩

/-- Block-wise density of a finite set of block inputs on the coordinates `F`:
every nonempty `T ⊆ F` and every value on `T` is hit by at most a `2^{-θ h |T|}` fraction. -/
def BlockDense {h m : ℕ} (θ : ℝ) (A : Finset (BlockInput h m)) (F : Finset (Fin m)) : Prop :=
  ∀ T : Finset (Fin m), T ⊆ F → T.Nonempty → ∀ u : BlockInput h m,
    ((A.filter (fun x => ∀ i ∈ T, x i = u i)).card : ℝ) ≤
      (2 : ℝ) ^ (-(θ * h * T.card)) * A.card

/-- Density of both marginals of the uniform distribution on the slice `Q_z`
on the free coordinates of `s`. -/
def SliceDense {h m : ℕ} (θ : ℝ) (Q : GadgetRectangle h m) (s : GadgetStructure h m)
    (z : Fin m → Bool) : Prop :=
  ∀ T : Finset (Fin m), T ⊆ freeSet s → T.Nonempty → ∀ u : BlockInput h m,
    (((slice Q z).filter (fun p => ∀ i ∈ T, p.1 i = u i)).card : ℝ) ≤
        (2 : ℝ) ^ (-(θ * h * T.card)) * (slice Q z).card ∧
    (((slice Q z).filter (fun p => ∀ i ∈ T, p.2 i = u i)).card : ℝ) ≤
        (2 : ℝ) ^ (-(θ * h * T.card)) * (slice Q z).card

/-- Number of points of `T` on which the deterministic protocol `P` disagrees with `F'`. -/
def errCount {X Y : Type} (P : Protocol X Y) (F' : X → Y → Bool) (T : Finset (X × Y)) : ℕ :=
  (T.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2)).card

/-- A depth-`d` deterministic protocol can be found that errs (with respect to the total
function `F'`) on at most a `2ε` fraction of each of any two finite sets of valid inputs. -/
def GoodApprox {X Y : Type} (d : ℕ) (F' : X → Y → Bool) (V : Set (X × Y)) (ε : ℝ) : Prop :=
  ∀ T₁ T₂ : Finset (X × Y), (↑T₁ : Set (X × Y)) ⊆ V → (↑T₂ : Set (X × Y)) ⊆ V →
    ∃ P : Protocol X Y, P.depth ≤ d ∧
      (errCount P F' T₁ : ℝ) ≤ 2 * ε * T₁.card ∧ (errCount P F' T₂ : ℝ) ≤ 2 * ε * T₂.card

/-- `1^{n/2} 0^{n/2}`. -/
def zeroOne (n : ℕ) : Fin n → Bool := fun i => decide (i.val < n / 2)

/-- Free coordinates in the right half. -/
noncomputable def rightFree {h n : ℕ} (s : GadgetStructure h n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => n / 2 ≤ j.val ∧ s.c j = none)

/-- The set `{z^{{j}} : j a free right coordinate}`. -/
noncomputable def flipJ {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) :
    Finset (Fin n → Bool) := by
  classical
  exact (rightFree s).image (fun j => flipSet z {j})

/-- Valid inputs of the lifted separating function. -/
def ValidSet (n : ℕ) : Set (BlockInput (gadgetLength n) n × BlockInput (gadgetLength n) n) :=
  {p | liftedFn n p.1 p.2 ≠ none}

/-- Invariant of the iterative phase of §4 (with `n = r*r`). -/
def IterInv (r d : ℕ)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ) : Prop :=
  rightWeight z = 0 ∧ leftWeight z + r * t = r * r / 2 ∧ s.Agrees z ∧ StructureBalanced R s ∧
  (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ) ∧
  (0.7 : ℝ) * ((multiSlice R (flipJ z s)).card : ℝ) ≤
    (((multiSlice R (flipJ z s)).filter (fun p => F' p.1 p.2 = true)).card : ℝ) ∧
  k + (s.width : ℝ) / 2 ≤ 2 * (d : ℝ) ^ 2 + d + 12 + t * ((d : ℝ) + 13)

end WatsonPseudodeterminism.MASeparation.LB


