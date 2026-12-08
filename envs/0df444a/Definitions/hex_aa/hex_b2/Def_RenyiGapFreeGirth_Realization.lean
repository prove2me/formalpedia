-- Prove2me | Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization
-- name    : RenyiGapFreeGirth_Realization
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:40.297982+00:00
-- url     : https://prove2.me/theorems/aab2dd7d-ff27-57f7-ad43-c76562f3accc
-- title:
--   The ordered field $K$ of order 256, the fibre $V_\ell$ and graph $\Gamma_\ell$, raw and encoded generators $P^{(\ell)}_i,U_j,\tilde U_j$, tensor-leg representations and branch matrices (104), (105)
-- statement:
--   $K$ is $\mathbb F_2(t_1,t_2,t_3)$ with $t_1^2+t_1+1=0$, $t_2^2+t_2+t_1=0$, $t_3^2+t_3+t_1t_2=0$ (38); $c_j$ is the element whose binary coefficient vector in the basis $1,t_1,t_2,t_1t_2,t_3,t_1t_3,t_2t_3,t_1t_2t_3$ has index $j$. For $\ell\ge2$, $V_\ell=\{v\in V(D(4\ell-3,256)):a_j(v)=0,\ 2\le j\le\ell-1\}$ and $\Gamma_\ell$ is the induced graph (93); the free coordinates are all except $u'_{jj}$, $2\le j\le\ell-1$. With the colour pairs $(c_0,c_1),\dots,(c_{254},c_{255})$, $P^{(\ell)}_ie_v=e_{u_i(v)}$ on $V_\ell$, $1\le i\le128$ (95). For $m\ge2$: $U_{32(i-1)+j}=P^{(3m)}_iP^{(3m)}_{64+j}(P^{(3m)}_i)^{-1}$ ($i\le64$, $j\le32$) (98) and $\tilde U_j=P^{(m)}_j$ ($j\le64$) (100). The tensor-leg representation is $\pi(x)=\bigotimes_{\beta\le r}\bigotimes_{\alpha\le8}\rho_m(x_{\alpha,\beta})$ on $\bigotimes\mathbb C^{q}$, $q=q_{3m}$, $\rho_m(g_j)=U_j$ (103), and $W_s=\pi(g_s)$ (104); the von Neumann construction uses $\tilde\pi(x_1,x_2)=\tilde\rho_m(x_1)\otimes\tilde\rho_m(x_2)$ and $\tilde W_{(1,j,\varepsilon)}=\tilde U_j^\varepsilon\otimes I$, $\tilde W_{(2,j,\varepsilon)}=I\otimes\tilde U_j^\varepsilon$ (105).
--
--   **Formalization Note** $K$ is the quotient of $\mathbb F_2[t_1,t_2,t_3]$ by the ideal of (38); vertex coordinates are stored as indices $j\in\mathrm{Fin}\,256$ of $c_j$, so the field order $c_0<\dots<c_{255}$ is the order of $\mathrm{Fin}\,256$. Generator indices are 0-based. The tensor product over legs is indexed by functions from legs to $V_\ell$, with entries the product of the leg entries; $\pi(x)$ multiplies along reduced words (equal to the representation's value). Index orderings (points before lines, lexicographic legs) are not needed by any statement.
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 3.5, Eq. (38), p. 11; Section 5.1, Eqs. (93)-(95), pp. 22-23; Section 5.2, Eqs. (98), (100), pp. 24-25; Section 5.3, Eqs. (102)-(105), pp. 25-26

import Mathlib
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel
import Definitions.hex_30.hex_1a.Def_RenyiGapFreeGirth_Graph

open Matrix

namespace RenyiGapFreeGirth

/-!
# The ordered field `K`, the fibre `V_ℓ`, raw and encoded generators, branch matrices

arXiv:2610.06533v1, Section 3.5, Eq. (38), p. 11; Section 5.1, Eqs. (93)-(95), pp. 22-23;
Section 5.2, Eqs. (98), (100), pp. 24-25; Section 5.3, Eqs. (102)-(105), pp. 25-26.

* `KRing = 𝔽₂[t₁, t₂, t₃] / (t₁² + t₁ + 1, t₂² + t₂ + t₁, t₃² + t₃ + t₁t₂)` is the field `K` of
  order 256 presented by (38); `cK j = c_j` is the element whose binary coefficient vector
  `(b₀, …, b₇)` in the basis `1, t₁, t₂, t₁t₂, t₃, t₁t₃, t₂t₃, t₁t₂t₃` has index `∑ b_j 2^j = j`.
  Coordinates of vertices over `K` are stored as these indices `j ∈ Fin 256`, so the vertex order
  "lexicographic in the field order `c₀ < ⋯ < c₂₅₅`" is the order of `Fin 256`.
* `InFibre ℓ v` : `a_j(v) = 0` for `2 ≤ j ≤ ℓ − 1`, in `D(4ℓ − 3, 256)`; `Vfib ℓ = V_ℓ` (93);
  `fibreGraph ℓ = Γ_ℓ`, the induced graph.
* `FreeIdx ℓ` : the positions other than those of `u'_jj`, `2 ≤ j ≤ ℓ − 1` (the free coordinates
  of (34)-(35)).
* `rawPerm ℓ i = P^{(ℓ)}_i`, `1 ≤ i ≤ 128` (95), for the colour pairs `(c_{2i−2}, c_{2i−1})`.
* `encU m j = U_{32(i−1)+j'} = P^{(3m)}_i P^{(3m)}_{64+j'} (P^{(3m)}_i)^{−1}` (98) and
  `vnU m j = Ũ_j = P^{(m)}_j`, `1 ≤ j ≤ 64` (100).
* `legRep U x = ⊗_{(α,β)} ρ(x_{α,β})` (102)-(103), with `ρ(w) = U_w`; `branch U s = π(g_s)` (104).
* `WMain m r = W_s` of (104) (`γ = 8`, `k = 2048`, legs carry `V_{3m}`); `WVN m = W̃_s` of (105)
  (`r = 1`, `γ = 2`, `k = 64`, legs carry `V_m`).
-/

noncomputable section

open MvPolynomial in
/-- The ideal of the relations (38). -/
def KIdeal : Ideal (MvPolynomial (Fin 3) (ZMod 2)) :=
  Ideal.span {X 0 ^ 2 + X 0 + 1, X 1 ^ 2 + X 1 + X 0, X 2 ^ 2 + X 2 + X 0 * X 1}

/-- The field `K` of order 256 of Section 3.5, presented by (38). -/
abbrev KRing := MvPolynomial (Fin 3) (ZMod 2) ⧸ KIdeal

open MvPolynomial in
/-- `c_j`: the element with binary coefficient vector of index `j` in the basis
`1, t₁, t₂, t₁t₂, t₃, t₁t₃, t₂t₃, t₁t₂t₃` (basis element `b` is `t₁^{b₀} t₂^{b₁} t₃^{b₂}`). -/
def cK (j : Fin 256) : KRing :=
  Ideal.Quotient.mk KIdeal
    (∑ b : Fin 8, if j.val.testBit b.val then
      (if b.val.testBit 0 then X 0 else 1) * (if b.val.testBit 1 then X 1 else 1) *
        (if b.val.testBit 2 then X 2 else 1)
    else 0)

/-- Membership in the zero fibre `V_ℓ` of `D(4ℓ − 3, 256)` (93). -/
def InFibre (ℓ : ℕ) (v : Vtx (4 * ℓ - 3) (Fin 256)) : Prop :=
  ∀ j, 2 ≤ j → j ≤ ℓ - 1 → aInv cK v j = 0

/-- The fibre `V_ℓ` (93). -/
def Vfib (ℓ : ℕ) : Type := {v : Vtx (4 * ℓ - 3) (Fin 256) // InFibre ℓ v}

instance (ℓ : ℕ) : DecidableEq (Vfib ℓ) := by
  unfold Vfib; infer_instance

open Classical in
instance (ℓ : ℕ) : Fintype (Vfib ℓ) := by
  unfold Vfib; infer_instance

/-- The coordinate graph `D(4ℓ − 3, 256)` over `K`. -/
def DK (ℓ : ℕ) : SimpleGraph (Vtx (4 * ℓ - 3) (Fin 256)) :=
  coordGraph cK (4 * ℓ - 3)

/-- `Γ_ℓ`: the subgraph of `D(4ℓ − 3, 256)` induced by `V_ℓ`. -/
def fibreGraph (ℓ : ℕ) : SimpleGraph (Vfib ℓ) :=
  (DK ℓ).comap (fun v : Vfib ℓ => v.1)

/-- Free coordinate positions: all positions except those of `u'_jj`, `2 ≤ j ≤ ℓ − 1`
(position `4j − 2`), which (34) determines. -/
def FreeIdx (ℓ : ℕ) : Type :=
  {p : Fin (4 * ℓ - 3) // ¬ ∃ j, 2 ≤ j ∧ j ≤ ℓ - 1 ∧ p.val + 1 = 4 * j - 2}

open Classical in
instance (ℓ : ℕ) : Fintype (FreeIdx ℓ) := by
  unfold FreeIdx; infer_instance

/-- The raw permutation matrices `P^{(ℓ)}_i` (95), `i = 1, …, 128` (here `i : Fin 128`, 0-based),
restrictions to `V_ℓ` of the paired-colour permutations for the pairs `(c_{2i}, c_{2i+1})`. -/
def rawPerm (ℓ : ℕ) (i : Fin 128) : Matrix (Vfib ℓ) (Vfib ℓ) ℝ :=
  fun w v => pairPerm cK (4 * ℓ - 3) (⟨2 * i.val, by omega⟩ : Fin 256)
    (⟨2 * i.val + 1, by omega⟩ : Fin 256) w.1 v.1

/-- The 2048 encoded permutation matrices (98) on `V_{3m}`: for the 0-based index
`32 i + j` (`i < 64`, `j < 32`), `U = P^{(3m)}_i P^{(3m)}_{64+j} (P^{(3m)}_i)^{−1}`. -/
def encU (m : ℕ) (jj : Fin 2048) : Matrix (Vfib (3 * m)) (Vfib (3 * m)) ℝ :=
  let ij : Fin 64 × Fin 32 := finProdFinEquiv.symm (Fin.cast (by norm_num) jj)
  rawPerm (3 * m) (Fin.castLE (by norm_num) ij.1) *
    rawPerm (3 * m) ⟨64 + ij.2.val, by omega⟩ *
    (rawPerm (3 * m) (Fin.castLE (by norm_num) ij.1))⁻¹

/-- The 64 raw generators `Ũ_j = P^{(m)}_j` (100) of the von Neumann construction. -/
def vnU (m : ℕ) (j : Fin 64) : Matrix (Vfib m) (Vfib m) ℝ :=
  rawPerm m (Fin.castLE (by norm_num) j)

/-- The tensor-leg representation (102)-(103): `π(x) = ⊗_{(α,β)} U_{x_{α,β}}`, acting on
`⊗_{legs} ℂ^V` (indexed by functions from legs to `V`). -/
def legRep {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (U : Fin k → Matrix V V ℝ) (x : G k γ r) : Matrix (Leg γ r → V) (Leg γ r → V) ℝ :=
  fun a b => ∏ l, wordEval U (x l) (a l) (b l)

/-- Branch matrices `W_s = π(g_s) = ⊗ B_{α,β}(s)` (104). -/
def branch {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (U : Fin k → Matrix V V ℝ) (s : Br k γ r) : Matrix (Leg γ r → V) (Leg γ r → V) ℝ :=
  legRep U (gs s)

/-- Input index of the main construction: `n = q_{3m}^{8r}`. -/
abbrev InMain (m r : ℕ) := Leg 8 r → Vfib (3 * m)

/-- The representation `π` of (103) for the main construction. -/
def piMain (m r : ℕ) : G 2048 8 r → Matrix (InMain m r) (InMain m r) ℝ :=
  legRep (encU m)

/-- The branch matrices `W_s` of (104). -/
def WMain (m r : ℕ) : Br 2048 8 r → Matrix (InMain m r) (InMain m r) ℝ :=
  branch (encU m)

/-- Input index of the von Neumann construction: `n = q_m²`. -/
abbrev InVN (m : ℕ) := Leg 2 1 → Vfib m

/-- The representation `π̃(x₁, x₂) = ρ̃_m(x₁) ⊗ ρ̃_m(x₂)` of Section 5.3. -/
def piVN (m : ℕ) : G 64 2 1 → Matrix (InVN m) (InVN m) ℝ :=
  legRep (vnU m)

/-- The 256 branch matrices `W̃_{(1,j,ε)} = Ũ_j^ε ⊗ I`, `W̃_{(2,j,ε)} = I ⊗ Ũ_j^ε` (105). -/
def WVN (m : ℕ) : Br 64 2 1 → Matrix (InVN m) (InVN m) ℝ :=
  branch (vnU m)

end

end RenyiGapFreeGirth


