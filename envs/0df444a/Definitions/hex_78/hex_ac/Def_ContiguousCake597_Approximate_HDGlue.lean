-- Prove2me | Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue
-- name    : ContiguousCake597_Approximate_HDGlue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:24:54.41407+00:00
-- url     : https://prove2.me/theorems/78acdfda-a6e0-4559-9f2c-ec54a9d883c1
-- title:
--   Glue definitions for End-of-Line ≤ threshold games
-- statement:
--   This file contains the glue definitions for the direct reduction End-of-Line $\le$ threshold games with $\kappa=1/12$:
--   - the pairing of an instance string with an answer string;
--   - the folded StrongSperner instance $\mathcal I(S,P)=\mathrm{fold}(\mathrm{PL}(C_{G(S,P)}))$ of an End-of-Line instance;
--   - the $0/1$ adjacency matrix of a threshold graph;
--   - the rational threshold decoding;
--   - the candidate endpoint $w_k$ read off copy $k$ of a threshold solution;
--   - the specified answer `decOut`, the first candidate that is an End-of-Line solution.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos arXiv:2209.15149 §3.2, §4.5.2; cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_8a.hex_40.Def_ContiguousCake597_Approximate_HDLine
import Definitions.hex_de.hex_40.Def_ContiguousCake597_Approximate_HDPL
import Definitions.hex_82.hex_8a.Def_ContiguousCake597_Approximate_HDKC
import Definitions.hex_96.hex_b6.Def_ContiguousCake597_Approximate_HDPC
import Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold
import Definitions.hex_6d.hex_71.Def_ContiguousCake597_Approximate_HDBase
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace ContiguousCake597.Approximate.HD

def pairEnc (s t : List Bool) : List (Option (Bool ⊕ Bool)) :=
  s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)

/-- The folded StrongSperner instance of the EOL instance `(S, P)`. -/
def IF (S P : ConstrSOSP.Circuit) : SSInst := foldAll (plSS (baseCol (eolGraph S P)))

/-- 0/1 adjacency matrix of a threshold graph. -/
def thrMat (G : HZTractability.ThrGraph) : Fin G.n → Fin G.n → ℚ :=
  fun u v => if G.adj u v then 1 else 0

/-- Rational threshold decoding. -/
def decQ (κ r : ℚ) : Option Bool :=
  if r ≤ κ then some false else if 1 - κ ≤ r then some true else none

/-- Candidate vertex of copy `k` (HARD_DESIGN §6). -/
def candW (S P : ConstrSOSP.Circuit) (gs : List KG) (z : Fin (kcompile gs).n → ℚ) (k : ℕ) : ℕ :=
  let x : ℕ → Option Bool := fun j => decQ (1/12) (z (kidx gs j))
  let c := plCoarse (baseCol (eolGraph S P))
    (unfoldAll (plSS (baseCol (eolGraph S P))) (pcPoint (IF S P).N 8 x k))
  ((c 0 + 1) / 4 - 1) / 6

open Classical in
/-- Specified output of the answer map: the first candidate (copies `k < 3·N·8²`) that is an
End-of-Line solution, else `0ⁿ`. -/
noncomputable def decOut (S P : ConstrSOSP.Circuit) (gs : List KG) (z : Fin (kcompile gs).n → ℚ) :
    List Bool :=
  match (List.range (3 * (IF S P).N * 8 * 8)).find?
      (fun k => decide (QuasiStrictNE.EOLSolution S P (bitsN S.n (candW S P gs z k)))) with
  | some k => bitsN S.n (candW S P gs z k)
  | none => List.replicate S.n false

end ContiguousCake597.Approximate.HD


