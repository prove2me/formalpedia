-- Prove2me | Definitions.hex_4c.hex_43.Def_ModularHypQEC_RibbonExtractor
-- name    : ModularHypQEC_RibbonExtractor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:46.203069+00:00
-- url     : https://prove2.me/theorems/4c438413-12f2-5177-9c92-5b62d99f08d3
-- title:
--   The ribbon extractor $E_\ell$ and the deformed codes $D_P$ for $X_C,Z_C,Y_C$ and $X_{C_1}Z_{C_2}$
-- statement:
--   **Setting S.** $G=\triangle(4,4,4)/\Gamma$ as in the semi-hyperbolic code, $L\ge2$, and an admissible seed loop with no blue (colour $c_B$) corner plaquette.
--
--   **Extractor (Section S6 A, Figure S42).** A boundary plaquette's surgery check is wide if the plaquette is blue or a corner, and standard otherwise. There are $2\ell+1$ layers. In odd layer $2a+1$ ($a=0,\dots,\ell$) the surgery checks $S(a,j)$ alternate in a closed loop with ancilla data qubits $A(a,j)$, and $S(a,j)$ acts on $A(a,j-1)$ and $A(a,j)$. Even layer $2b+2$ ($b=0,\dots,\ell-1$) has ancilla data qubits $B(b,j,0)$, plus $B(b,j,1)$ for wide $j$, which join $S(b,j)$ and $S(b+1,j)$. It also has an orange check $O(b,j)$ on $A(b,j)$, $A(b+1,j)$, $B(b,j,\mathrm{last})$ and $B(b,j+1,0)$, and, for wide $j$, an orange check $W(b,j)$ on $B(b,j,0)$ and $B(b,j,1)$. So a standard (wide) surgery check touches 3 (4) ancilla qubits in the first and last layer and 4 (6) in the middle layers. The orange checks have weight 4, or 2 for $W$.
--
--   **Targets.** $X_C$, $Z_C$, $Y_C$ on side $\sigma$, and $X_{C_1}Z_{C_2}$ ($C_1\neq C_2$) with $X_{C_1}$ on side $\sigma$ and $Z_{C_2}$ on side $1-\sigma$. Up to stabilizers and phase these are the 15 non-trivial products of $X_B,X_R,Z_B,Z_R$. The target logical is the corresponding product of $X^\sigma_C$, $Z^\sigma_C$.
--
--   **Deformed code $D_P$** on the base and extractor data qubits (all ancilla data qubits start in $|0\rangle$). Its generators are:
--   - the base generators of the non-boundary plaquettes, unchanged;
--   - the surgery checks, with $X$ on their ancilla qubits. On layer 1 the check of $u_j$ also has, on the base code: for $X_{C_1}$, $X$ on the side-$\sigma$ qubits of $u_j$ if $u_j$ has colour $\neq C_1$; for $Z_{C_1}$ (Corollary 1), $Z$ instead; for $Y_{C_1}$ (Corollary 2), $Y$ instead; for $X_{C_1}Z_{C_2}$ (Corollary 3), $X$ on side $\sigma$ if the colour is $\neq C_1$ and $Z$ on side $1-\sigma$ if it is $\neq C_2$;
--   - the X and Z generators of each boundary plaquette $u_j$, deformed: they gain $Z$ on $A(0,j-1)$ if they anticommute with the base part of the neighbouring check $S(0,j-1)$, and on $A(0,j)$ if they anticommute with that of $S(0,j+1)$;
--   - the orange checks, with $Z$ on their qubits.
--
--   **Formalization Note** The adjacency follows Figure S42. The orange check of $A(b,j)$ meets the last even-layer qubit of check $j$ and the first one of check $j+1$. The deformation rule is the paper's "gain support on a given ancilla data qubit in the first layer if their corresponding neighboring X surgery check had been extended into the data qubits of the code", applied to the anticommuting Pauli type. So only Z (X) boundary generators are deformed for X (Z) targets, and both for Y and XZ targets. The construction is stated for every $\ell$; the paper's construction (layers 1-2 repeated $\ell-1$ times, then a copy of layer 1) needs $\ell\ge1$, which the theorems assume.
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S6 A-B, SI pp. 44-48 (PDF 63-67), Figures S42-S44

import Mathlib
import Definitions.hex_e2.hex_30.Def_ModularHypQEC_SeedLoop

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Classical

namespace ModularHypQEC

/-!
# The ribbon extractor `E_ℓ` and the deformed codes `D_P`

Higgott et al., arXiv:2610.03682v1, Section S6 A-B (SI pp. 44-48 = PDF 63-67), Figures S42-S44.

**Extractor (Section S6 A, Figure S42).** Let `u j` (`j` in cyclic order) be the boundary
stabilizers of an admissible seed loop. The surgery check of `u j` is *wide* when `u j` is blue
(colour `cB`) or a corner plaquette, and *standard* otherwise. The extractor has `2ℓ + 1` layers:
* odd layer `2a + 1` (`a = 0, …, ℓ`): one surgery check `S(a, j)` for every `j`, alternating in a
  closed loop with one ancilla data qubit `A(a, j)` between `S(a, j)` and `S(a, j+1)`; the
  surgery check acts on `A(a, j−1)` and `A(a, j)`;
* even layer `2b + 2` (`b = 0, …, ℓ − 1`): ancilla data qubits `B(b, j, 0)` (and `B(b, j, 1)` when
  `j` is wide) attached to `S(b, j)` and `S(b+1, j)`; an orange check `O(b, j)` for every
  `A(b, j)`, acting on `A(b, j)`, `A(b+1, j)` and the two adjacent layer-`2b+2` qubits
  `B(b, j, last)` and `B(b, j+1, 0)`; and an orange check `W(b, j)` for every wide `j`, acting on
  `B(b, j, 0)` and `B(b, j, 1)`.
So a standard (wide) surgery check acts on 3 (4) ancilla qubits in the first and last odd layer
and on 4 (6) in the middle ones, and the orange checks have weight 4 (and 2 for `W`).

**Deformed codes (Section S6 B, Corollaries 1-3, Figures S43-S44).** For a target `P` the
deformed code `D_P` on the base and ancilla data qubits has the generators
* every base generator on a plaquette that is not a boundary stabilizer, unchanged;
* the surgery checks `S(a, j)`: `X` on their ancilla qubits; on layer 1 also the base part of
  `P` on the boundary stabilizer `u j`:
  - `P = X_{C₁}` (side `σ`): `X` on the side-`σ` qubits of `u j` when `u j` has colour `≠ C₁`;
  - `P = Z_{C₁}` (Corollary 1): `Z` instead of `X`;
  - `P = Y_{C₁}` (Corollary 2): `Y` instead of `X`;
  - `P = X_{C₁}Z_{C₂}`, `C₁ ≠ C₂` (Corollary 3): `X` on the side-`σ` qubits when the colour is
    `≠ C₁` and `Z` on the side-`(1−σ)` qubits when the colour is `≠ C₂`;
* the boundary X and Z generators of `u j`, deformed to gain `Z` on the layer-1 ancilla data
  qubit `A(0, j−1)` when they anticommute with the base part of the neighbouring surgery check
  `S(0, j−1)`, and on `A(0, j)` when they anticommute with that of `S(0, j+1)` ("they will gain
  support on a given ancilla data qubit in the first layer if their corresponding neighboring X
  surgery check had been extended into the data qubits of the code");
* the orange checks: `Z` on their qubits.
All ancilla data qubits are prepared in `|0⟩`.
-/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable (r : Fin 3 → G) (L : ℕ) (cB : Fin 3) (γ : SeedLoop G) (ℓ : ℕ)

namespace SeedLoop

/-- The surgery check of the boundary stabilizer `u j` is wide: `u j` is blue or a corner. -/
def IsWide (j : γ.PIdx L) : Prop := fineCol r L (γ.u r L j) = cB ∨ j.2.1 = 0

/-- Ancilla data qubits `A(a, j)` of the odd layers `2a + 1`, `a = 0, …, ℓ`. -/
abbrev OddQ := Fin (ℓ + 1) × γ.PIdx L

/-- Ancilla data qubits `B(b, j, e)` of the even layers `2b + 2`, `b = 0, …, ℓ − 1`
(`e = 1` only for wide `j`). -/
abbrev EvenQ := {x : Fin ℓ × γ.PIdx L × Fin 2 // x.2.2 = 0 ∨ γ.IsWide r L cB x.2.1}

/-- All ancilla data qubits of the extractor `E_ℓ`. -/
abbrev AncQ := γ.OddQ L ℓ ⊕ γ.EvenQ r L cB ℓ

/-- All data qubits of the deformed code: base qubits and extractor qubits. -/
abbrev DQ := Qb G L ⊕ γ.AncQ r L cB ℓ

/-- Ancilla support of the surgery check `S(a, j)`: `A(a, j−1)`, `A(a, j)` and the even-layer
qubits of `j` in the adjacent even layers `2a` and `2a + 2`. -/
def surgAnc (a : Fin (ℓ + 1)) (j : γ.PIdx L) : Finset (γ.AncQ r L cB ℓ) :=
  Finset.univ.filter fun q =>
    Sum.elim (fun o : γ.OddQ L ℓ => o.1 = a ∧ (o.2 = γ.pprev j ∨ o.2 = j))
      (fun e : γ.EvenQ r L cB ℓ => e.1.2.1 = j ∧ (e.1.1.1 + 1 = a.1 ∨ e.1.1.1 = a.1)) q

/-- Support of the orange check `O(b, j)`: `A(b, j)`, `A(b+1, j)`, the last layer-`2b+2` qubit of
`j` and the first one of `j + 1`. -/
def orangeAnc (b : Fin ℓ) (j : γ.PIdx L) : Finset (γ.AncQ r L cB ℓ) :=
  Finset.univ.filter fun q =>
    Sum.elim (fun o : γ.OddQ L ℓ => o.2 = j ∧ (o.1.1 = b.1 ∨ o.1.1 = b.1 + 1))
      (fun e : γ.EvenQ r L cB ℓ => e.1.1 = b ∧
        ((e.1.2.1 = j ∧ e.1.2.2.1 = (if γ.IsWide r L cB j then 1 else 0)) ∨
          (e.1.2.1 = γ.pnext j ∧ e.1.2.2 = 0))) q

/-- Support of the orange check `W(b, j)` of a wide `j`: `B(b, j, 0)` and `B(b, j, 1)`. -/
def wideAnc (b : Fin ℓ) (j : γ.PIdx L) : Finset (γ.AncQ r L cB ℓ) :=
  Finset.univ.filter fun q =>
    Sum.elim (fun _ : γ.OddQ L ℓ => False)
      (fun e : γ.EvenQ r L cB ℓ => e.1.1 = b ∧ e.1.2.1 = j) q

end SeedLoop

/-- The logical operators measured by the ribbon extractor (Section S6 B, Corollaries 1-3):
`X_C`, `Z_C`, `Y_C` on side `σ` of the loop, and `X_{C₁}Z_{C₂}` with `X_{C₁}` on side `σ` and
`Z_{C₂}` on side `1 − σ` (`C₁ ≠ C₂`). Up to stabilizers and phase these are the 15 non-trivial
products of `X_B, X_R, Z_B, Z_R`. -/
inductive Target
  | X (c : Fin 3) (σ : Fin 2)
  | Z (c : Fin 3) (σ : Fin 2)
  | Y (c : Fin 3) (σ : Fin 2)
  | XZ (c₁ c₂ : Fin 3) (σ : Fin 2)

namespace Target

/-- `X_{C₁}Z_{C₂}` requires `C₁ ≠ C₂`. -/
def Valid : Target → Prop
  | XZ c₁ c₂ _ => c₁ ≠ c₂
  | _ => True

/-- The colour excluded from, and the side of, the X part of the target. -/
def xPart : Target → Option (Fin 3 × Fin 2)
  | X c σ => some (c, σ)
  | Z _ _ => none
  | Y c σ => some (c, σ)
  | XZ c₁ _ σ => some (c₁, σ)

/-- The colour excluded from, and the side of, the Z part of the target. -/
def zPart : Target → Option (Fin 3 × Fin 2)
  | X _ _ => none
  | Z c σ => some (c, σ)
  | Y c σ => some (c, σ)
  | XZ _ c₂ σ => some (c₂, 1 - σ)

end Target

namespace SeedLoop

/-- The base-code part of one Pauli type of the layer-1 surgery check of `u j`: the side-`σ`
qubits of `u j` if `u j` has colour `≠ C`. -/
def checkPart (o : Option (Fin 3 × Fin 2)) (j : γ.PIdx L) : Qb G L → ZMod 2 :=
  match o with
  | none => 0
  | some (C, σ) => if fineCol r L (γ.u r L j) ≠ C then ind (γ.side r L j σ) else 0

/-- The base-code part of the layer-1 surgery check of `u j` for the target `P`. -/
def surgBase (P : Target) (j : γ.PIdx L) : Pauli (Qb G L) :=
  (γ.checkPart r L P.xPart j, γ.checkPart r L P.zPart j)

/-- One Pauli type of the target logical: `V(α^σ_C)`. -/
def logicalPart (o : Option (Fin 3 × Fin 2)) : Qb G L → ZMod 2 :=
  match o with
  | none => 0
  | some (C, σ) => ind (γ.logicalSupport r L C σ)

/-- The target logical operator on the base code: `X^σ_C`, `Z^σ_C`, `Y^σ_C` or
`X^σ_{C₁} Z^{1−σ}_{C₂}`. -/
def targetLogical (P : Target) : Pauli (Qb G L) :=
  (γ.logicalPart r L P.xPart, γ.logicalPart r L P.zPart)

/-- A base-code Pauli operator, tensored with the identity on the extractor. -/
def embedBase (p : Pauli (Qb G L)) : Pauli (γ.DQ r L cB ℓ) :=
  (Sum.elim p.1 0, Sum.elim p.2 0)

/-- `X` on a set of ancilla qubits. -/
def ancX (S : Finset (γ.AncQ r L cB ℓ)) : Pauli (γ.DQ r L cB ℓ) := (Sum.elim 0 (ind S), 0)

/-- `Z` on a set of ancilla qubits. -/
def ancZ (S : Finset (γ.AncQ r L cB ℓ)) : Pauli (γ.DQ r L cB ℓ) := (0, Sum.elim 0 (ind S))

/-- The surgery check `S(a, j)` of the deformed code for `P`. -/
def surgCheck (P : Target) (a : Fin (ℓ + 1)) (j : γ.PIdx L) : Pauli (γ.DQ r L cB ℓ) :=
  (if a = 0 then γ.embedBase r L cB ℓ (γ.surgBase r L P j) else 0) +
    γ.ancX r L cB ℓ (γ.surgAnc r L cB ℓ a j)

/-- The deformed boundary generator: the base generator `g` of the boundary plaquette `u j`
gains `Z` on `A(0, j−1)` if it anticommutes with the base part of `S(0, j−1)` and on `A(0, j)`
if it anticommutes with the base part of `S(0, j+1)`. -/
def deformedBoundary (P : Target) (j : γ.PIdx L) (g : Pauli (Qb G L)) :
    Pauli (γ.DQ r L cB ℓ) :=
  γ.embedBase r L cB ℓ g +
    γ.ancZ r L cB ℓ (Finset.univ.filter fun q =>
      (q = Sum.inl (0, γ.pprev j) ∧ symp g (γ.surgBase r L P (γ.pprev j)) ≠ 0) ∨
      (q = Sum.inl (0, j) ∧ symp g (γ.surgBase r L P (γ.pnext j)) ≠ 0))

/-- Generator labels of `D_P`: non-boundary base generators, boundary base generators,
surgery checks, orange checks `O`, orange checks `W`. -/
abbrev DefIdx :=
  ({v : FineVertex r L // v ∉ Set.range (γ.u r L)} × Fin 2) ⊕ (γ.PIdx L × Fin 2) ⊕
    (Fin (ℓ + 1) × γ.PIdx L) ⊕ (Fin ℓ × γ.PIdx L) ⊕
    {x : Fin ℓ × γ.PIdx L // γ.IsWide r L cB x.2}

/-- The stabilizer generators of the deformed code `D_P` for the extractor `E_ℓ`. -/
def deformedGen (P : Target) : γ.DefIdx r L cB ℓ → Pauli (γ.DQ r L cB ℓ) :=
  Sum.elim (fun vb => γ.embedBase r L cB ℓ (baseGen r L (vb.1.1, vb.2)))
    (Sum.elim (fun jb => γ.deformedBoundary r L cB ℓ P jb.1 (baseGen r L (γ.u r L jb.1, jb.2)))
      (Sum.elim (fun aj => γ.surgCheck r L cB ℓ P aj.1 aj.2)
        (Sum.elim (fun bj => γ.ancZ r L cB ℓ (γ.orangeAnc r L cB ℓ bj.1 bj.2))
          (fun w => γ.ancZ r L cB ℓ (γ.wideAnc r L cB ℓ w.1.1 w.1.2)))))

/-- The product (up to phase) of all surgery checks of all odd layers. -/
def surgeryProduct (P : Target) : Pauli (γ.DQ r L cB ℓ) :=
  ∑ aj : Fin (ℓ + 1) × γ.PIdx L, γ.surgCheck r L cB ℓ P aj.1 aj.2

end SeedLoop

/-- **Setting S** (Section S6): `G = △(4,4,4)/Γ` gives an 8.8.8 semi-hyperbolic colour code
`8.8.8-|F△|-L` with `L ≥ 2`, and `γ` is an admissible seed loop with no blue (colour `cB`) corner
plaquette. -/
def SettingS (r : Fin 3 → G) (L : ℕ) (cB : Fin 3) (γ : SeedLoop G) : Prop :=
  IsTriangleQuotient444 r ∧ 2 ≤ L ∧ γ.IsAdmissible r L cB

end ModularHypQEC


