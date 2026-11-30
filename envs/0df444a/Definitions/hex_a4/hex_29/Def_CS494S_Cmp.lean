-- Prove2me | Definitions.hex_a4.hex_29.Def_CS494S_Cmp
-- name    : CS494S_Cmp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:41.224449+00:00
-- url     : https://prove2.me/theorems/a429a2dc-aa5f-583f-af2b-92135964b534
-- title:
--   Symmetric-gate comparator and rank selection stages
-- statement:
--   Symmetric-gate stages of a constant-depth comparator and of a ranking group sort, used in the catalytic sorting construction.
--
--   **Counting gates.** For $n\in\mathbb N$ and a Boolean family $f:\mathbb N\to\{0,1\}$ let $\mathrm{cnt}_n(f)=\#\{i<n : f(i)\}$. Then $\mathrm{OR}_n(f)=[\mathrm{cnt}_n(f)>0]$, $\mathrm{XOR}_n(f)=[\mathrm{cnt}_n(f)\text{ odd}]$, and $\mathrm{NOR}_{n,j}(f)=[\mathrm{cnt}_n(i\mapsto [j<i]\wedge f(i))=0]$ (no $f(i)$ with $j<i<n$). Each is a symmetric gate.
--
--   **Comparator.** Fix $F,Q\ge1$ and numbers $x,y<2^{Q^2F}$. Bit $wF+s$ ($s<F$) is lane $s$ of word $w$, and word $w=\gamma Q+q$ ($q<Q$) lies in super-block $\gamma$. The stages are
--   1. $d_{w,s}=x_{wF+s}\oplus y_{wF+s}$ and $D_w=\mathrm{OR}_s\, d_{w,s}$;
--   2. $S_\gamma=\mathrm{OR}_q D_{\gamma Q+q}$, $U_\gamma=S_\gamma\wedge \mathrm{NOR}_{\gamma'>\gamma}S_{\gamma'}$ (top super-block with a difference);
--   3. $Z_q=\mathrm{XOR}_\gamma (U_\gamma\wedge D_{\gamma Q+q})$ and similarly $X_{q,s}$, $\Delta_{q,s}$ selecting the bits of $x$ and the differences in the selected super-block;
--   4. $V_q=Z_q\wedge \mathrm{NOR}_{q'>q}Z_{q'}$ (top word), then $X'_s=\mathrm{XOR}_q(V_q\wedge X_{q,s})$, $\Delta'_s=\mathrm{XOR}_q(V_q\wedge\Delta_{q,s})$;
--   5. $T_s=\Delta'_s\wedge\mathrm{NOR}_{s'>s}\Delta'_{s'}$ (top lane), $E_s=T_s\wedge X'_s$, and the output $\mathrm{cmpOut}=\mathrm{XOR}_s E_s$.
--
--   **Ranking selection.** For keys $k(0),\dots,k(g-1)$, $\mathrm{selBit}(g,k,q,t)=\mathrm{XOR}_{a<g}\big([\#\{b<g: k(b)<k(a)\}=q]\wedge \mathrm{bit}_t(k(a))\big)$.
--
--   **Formalization Note.** All stages are Boolean-valued Lean functions in namespace `CS494S.Cmp`; `cnt` is a `Finset.card` over `Finset.range n`.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3, proof of Corollary 3.3 (constant-depth comparison [CSV84] and selection of the output value from the ordering)

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

namespace CS494S.Cmp

def cnt (n : ℕ) (f : ℕ → Bool) : ℕ := ((Finset.range n).filter (fun i => f i = true)).card

def bor (n : ℕ) (f : ℕ → Bool) : Bool := decide (0 < cnt n f)
def bxs (n : ℕ) (f : ℕ → Bool) : Bool := decide (cnt n f % 2 = 1)
def snor (n j : ℕ) (f : ℕ → Bool) : Bool := decide (cnt n (fun i => decide (j < i) && f i) = 0)

section
variable (F Q x y : ℕ)

def bit (v w s : ℕ) : Bool := v.testBit (w * F + s)
def dd (w s : ℕ) : Bool := bit F x w s != bit F y w s
def DD (w : ℕ) : Bool := bor F (dd F x y w)
def SG (γ : ℕ) : Bool := bor Q (fun q => DD F x y (γ * Q + q))
def NG (γ : ℕ) : Bool := snor Q γ (SG F Q x y)
def U (γ : ℕ) : Bool := SG F Q x y γ && NG F Q x y γ
def A (γ q : ℕ) : Bool := U F Q x y γ && DD F x y (γ * Q + q)
def AX (γ q s : ℕ) : Bool := U F Q x y γ && bit F x (γ * Q + q) s
def AD (γ q s : ℕ) : Bool := U F Q x y γ && dd F x y (γ * Q + q) s
def Z (q : ℕ) : Bool := bxs Q (fun γ => A F Q x y γ q)
def XS (q s : ℕ) : Bool := bxs Q (fun γ => AX F Q x y γ q s)
def DS (q s : ℕ) : Bool := bxs Q (fun γ => AD F Q x y γ q s)
def NZ (q : ℕ) : Bool := snor Q q (Z F Q x y)
def V (q : ℕ) : Bool := Z F Q x y q && NZ F Q x y q
def BX (q s : ℕ) : Bool := V F Q x y q && XS F Q x y q s
def BD (q s : ℕ) : Bool := V F Q x y q && DS F Q x y q s
def XB (s : ℕ) : Bool := bxs Q (fun q => BX F Q x y q s)
def DB (s : ℕ) : Bool := bxs Q (fun q => BD F Q x y q s)
def ND (s : ℕ) : Bool := snor F s (DB F Q x y)
def T (s : ℕ) : Bool := DB F Q x y s && ND F Q x y s
def E (s : ℕ) : Bool := T F Q x y s && XB F Q x y s
def cmpOut : Bool := bxs F (E F Q x y)

end

def selBit (g : ℕ) (k : ℕ → ℕ) (q t : ℕ) : Bool :=
  bxs g (fun a => decide (cnt g (fun b => decide (k b < k a)) = q) && (k a).testBit t)

end CS494S.Cmp


