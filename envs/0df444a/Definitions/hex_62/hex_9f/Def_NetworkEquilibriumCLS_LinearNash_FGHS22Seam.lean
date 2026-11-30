-- Prove2me | Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Seam
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:54:22.151275+00:00
-- url     : https://prove2.me/theorems/629ff6b0-6644-5de6-b81a-c7f3d52dcf72
-- title:
--   Abstract boundary labels of the FGHS22 big squares (seam bookkeeping)
-- statement:
--   Bookkeeping for the seams between neighbouring big squares in the FGHS22 grid construction (the KKT instance built from an End-of-Line/Iter instance).
--
--   Inside a big square of side $K$, a local coordinate $i \in \{0,\dots,K\}$ near the square's boundary is compressed to an *abstract coordinate* $\hat\imath \in \{0,\dots,18\}$: $0$ and $18$ denote the two ends, $9+d$ denotes offset $d \in [-7,7]$ from the centre, and $1$ and $17$ denote the remaining low and high positions. The function $\tau_h(a)$ maps an abstract coordinate to the corresponding coordinate of a template of half-width $h$ ($h = 4$ for ordinary templates, $h = 8$ for the crossing templates $G_7$, $O_7$).
--
--   1. `albl t a b` is the colour/arrow label of a big square of type $t$ at abstract coordinates $(a,b)$: the template label for the eighteen template types, and the boundary labels of PLS-Labyrinths $A$ and $B$ (the latter obtained from $A$ by reflection and colour swap).
--   2. `Rcls`, `Lcls`, `Tcls`, `Bcls` classify a big-square type by the label pattern along its right, left, top and bottom edge, respectively. Two types whose facing edges have the same class carry matching labels along the seam.
--   3. `rowPairs` lists the pairs $(\hat\imath, \widehat{\imath+1})$ that can occur for consecutive local coordinates, and `allT`, `fl`, `hi` are the finite ranges used by the seam checks.
--
--   These definitions reduce every grid cell straddling a seam between two big squares to a finite Boolean check.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (construction, Figures 5–9) and Section 4.3, proof of Lemma 4.3 (p. 42)

import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace Seam

/-- Template coordinate of an abstract local coordinate `a ∈ {0,…,18}` (0 = left end, 1 = below the
centre window, `9 + d` = offset `d ∈ [-7,7]` from the centre, 17 = above the window, 18 = right end)
for a template of half-width `h`. -/
def tauA (a h : ℤ) : ℤ :=
  if a = 0 then 0 else if a = 18 then 2 * h else if |a - 9| ≤ h - 1 then a - 9 + h
  else if a < 9 then 1 else 2 * h - 1

/-- Label of PLS-Labyrinth A at an abstract point near the boundary of the big square. -/
def absLA (a b : ℤ) : Colour × Arrow :=
  if a < 6 ∧ b = 8 then kD else if a < 6 ∧ b = 9 then oR else if a < 6 ∧ b = 10 then oU
  else if b < 6 ∧ a = 8 then kD else if b < 6 ∧ a = 9 then gR else if b < 6 ∧ a = 10 then gU
  else kL

/-- Label of a big square of type `t` at abstract local coordinates `(a, b)`. -/
def albl (t : BigType) (a b : ℤ) : Colour × Arrow :=
  match t with
  | .LA => absLA a b
  | .LB => let p := absLA (18 - a) (18 - b); (p.1.swap, p.2)
  | .G7 => tget tG7 (tauA a 8) (tauA b 8)
  | .O7 => tget tO7 (tauA a 8) (tauA b 8)
  | t => tget (bigTmpl t) (tauA a 4) (tauA b 4)

/-- right-edge class (local column `K`) and left-edge class (local column `0`) -/
def Rcls : BigType → ℕ
  | .G1 | .G4 | .G5 | .G7 | .S | .LB => 1
  | .O1 | .O3 | .O7 => 2
  | _ => 0
def Lcls : BigType → ℕ
  | .G1 | .G3 | .G7 => 1
  | .O1 | .O4 | .O5 | .O7 | .LA => 2
  | .E2 => 3
  | .S => 4
  | _ => 0
def Tcls : BigType → ℕ
  | .G2 | .G3 | .G7 => 1
  | .O2 | .O4 | .O6 | .O7 | .LB => 2
  | .E2 | .S => 3
  | _ => 0
def Bcls : BigType → ℕ
  | .G2 | .G4 | .G6 | .G7 | .LA => 1
  | .O2 | .O3 | .O7 => 2
  | .E2 => 3
  | .S => 4
  | _ => 0

def e2s : BigType → Bool
  | .E2 | .S => true
  | _ => false

def rowPairs : List (ℤ × ℤ) :=
  [(0,1),(0,2),(1,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),
   (12,13),(13,14),(14,15),(15,16),(16,17),(16,18),(17,17),(17,18)]

def allT : List BigType := [.G1,.G2,.G3,.G4,.G5,.G6,.G7,.O1,.O2,.O3,.O4,.O5,.O6,.O7,.E1,.E2,.S,.LA,.LB]
def fl : List Bool := [false, true]
def hi : List ℤ := [16, 17]

end Seam
end NetworkEquilibriumCLS.LinearNash.FGHS22


