-- Prove2me | Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
-- name    : WeldedTreeLB_Oracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:03.619698+00:00
-- url     : https://prove2.me/theorems/6d6b159a-2c98-5782-93ea-136a0de7379e
-- title:
--   Compressed welded tree oracle cwO (Definition 3.3), its sanitized version cwO̅, the protected compression wĈ, and compressed initialization
-- statement:
--   Section 3.2, Section 4 (p. 20).
--
--   - The database $|P,W\rangle$: a partial labeling $P$ and partial matchings $W_r,W_g,W_b$.
--   - Edge compression $C_E$ (54): with $u=P^{-1}(x)$, $C^{W_c}_u$ on $W_c$ if $u$ is a non-$c$ left leaf, $F_{W_c}C^{W_c}_uF_{W_c}$ if a non-$c$ right leaf, identity otherwise. Label compression $C_L$ (55): $C^P_v\otimes1_W$ with $v=N^W_c(u)$ when $u,v\ne\perp$, identity otherwise. The local operator is selected by the basis state it acts on.
--   - $\mathrm{wC}=C_EC_L$, $\mathrm{cwO}=\mathrm{wC}\cdot\mathrm{wP}\cdot\mathrm{wC}^\dagger$ (56), with $\mathrm{wP}$ the database lookup (53); $\overline{\mathrm{wC}}$, $\overline{\mathrm{cwO}}$ with every local $C$ replaced by $\overline C$ (57).
--   - The restricted compression $C^S_x$ of Lemma 2.4 and its sanitized version $C^S_x\Pi_x$; the protected sanitized compression $\widehat{\mathrm{wC}}$: $\overline{\mathrm{wC}}$ whose weld compression's uniform vector runs over the eligible opposite endpoints not yet labeled in $P$ (block fixed if that set is exhausted).
--   - Initialization: forward label queries $C^P_vP_0(C^P_v)^\dagger$ (ordinary) or $\overline C^P_vP_0(\overline C^P_v)^\dagger$ (sanitized) writing $P(v)$ into the input registers, from the empty database; the joint states after $q$ queries to $\mathrm{cwO}$ or $\overline{\mathrm{cwO}}$.
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Section 3.2, eqs. (54)-(57), p. 13; Definition 3.3, p. 13; Lemma 2.4, p. 7; Section 4, p. 20

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded

/-!
# The compressed welded tree oracle `cwO`, its sanitized and protected versions

Section 3.2 (eqs. (54)–(57), Definition 3.3, pp. 12–13) and the protected sanitized compression
`wĈ` of Section 4 (p. 20) of arXiv:2609.26712v1, together with the compressed initialization by
forward label queries (p. 13) and the compressed experiments of Lemma 3.4, Corollary 3.5 and
Lemma 4.2.
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

variable {n : ℕ}

/-- The welded tree database `|P, W⟩ ∈ H = H_P ⊗ ⨂_c H_{W_c}`: a partial labeling `P` and three
partial weld matchings (Section 3.2). -/
abbrev WDb (n : ℕ) := LabelDb n × WeldDb n

/-- The empty welded tree database. -/
def emptyDb (n : ℕ) : WDb n := (⊥, fun _ => ⊥)

/-! ### Compression with a restricted extension set (Lemma 2.4, p. 7) -/

section Restricted

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Classical in
/-- The extensions `I[x → y]` with `y ∈ S_{x,I}`. -/
noncomputable def extensionsIn (S : PEquiv α β → Finset β) (I : PEquiv α β) (x : α) :
    Finset (PEquiv α β) :=
  (extensions I x).filter fun J => ∃ y ∈ S I, J x = some y

/-- `|+^S_{x,I}⟩ = |S_{x,I}|^{-1/2} ∑_{y ∈ S_{x,I}} |I[x → y]⟩` (Lemma 2.4, p. 7), with
`S_{x,I}` intersected with `[M] ∖ Im(I)`. -/
noncomputable def plusVecIn (S : PEquiv α β → Finset β) (I : PEquiv α β) (x : α) :
    Hil (PEquiv α β) :=
  ((Real.sqrt ((extensionsIn S I x).card : ℝ))⁻¹ : ℂ) • ∑ J ∈ extensionsIn S I x, ket J

open Classical in
/-- `C^S_x`: obtained from (2) by replacing `|+_{x,I}⟩` with `|+^S_{x,I}⟩` (Lemma 2.4, p. 7). It
swaps `|I⟩` with `|+^S_{x,I}⟩` and fixes their orthogonal complement. When `S_{x,I}` has no
element outside `Im(I)` the block of `I` is left fixed (this case does not occur in the source,
where every `S_{x,I}` is nonempty). -/
noncomputable def compressIn (S : PEquiv α β → Finset β) (x : α) : Op (PEquiv α β) :=
  1 + ∑ I ∈ Finset.univ.filter (fun I : PEquiv α β => I x = none ∧ (extensionsIn S I x).Nonempty),
    (ketBra (plusVecIn S I x) (ket I) + ketBra (ket I) (plusVecIn S I x) -
      ketBra (ket I) (ket I) - ketBra (plusVecIn S I x) (plusVecIn S I x))

/-- The sanitized restricted compression `C̄^S_x := C^S_x Π_x` (adjoint `Π_x (C^S_x)†`), "defined
using the same projector `Π_x`" (Lemma 2.4, p. 7, with eq. (7)). -/
noncomputable def sanCompressIn (S : PEquiv α β → Finset β) (x : α) : Op (PEquiv α β) :=
  compressIn S x * domProj x

end Restricted

/-! ### Local operators on the welded tree database -/

/-- An operator on the label database `H_P`, identity on the weld databases. -/
noncomputable def onLabel (T : Op (LabelDb n)) : Op (WDb n) :=
  ofMat fun D D' => if D.2 = D'.2 then entry T D.1 D'.1 else 0

open Classical in
/-- An operator on the color-`c` weld database `H_{W_c}`, identity on the other databases. -/
noncomputable def onWeld (c : Color) (T : Op (PEquiv (NonC n c) (NonC n c))) : Op (WDb n) :=
  ofMat fun D D' =>
    if D.1 = D'.1 ∧ ∀ c', c' ≠ c → D.2 c' = D'.2 c' then entry T (D.2 c) (D'.2 c) else 0

/-- An operator on query registers and database whose action on `|x, c, z⟩|D⟩` is
`|x, c, z⟩ ⊗ κ(x, c, z; D)|D⟩` (the local operator is selected by the basis state it acts on, as
in eqs. (54)–(55)). -/
noncomputable def colCtrl (κ : WQ n → WDb n → Op (WDb n)) : Op (WQ n × WDb n) :=
  ofMat fun a a' => if a.1 = a'.1 then entry (κ a'.1 a'.2) a.2 a'.2 else 0

/-- The local weld compression selected by the query `(x, c)` on the database `D`: with
`u = P^{-1}(x)`, if `u` is a non-`c` leaf of side `s` with index `a`, the operator
`κ c s a P` on `H_{W_c}`; otherwise the identity. -/
noncomputable def edgeLocal
    (κ : (c : Color) → Bool → NonC n c → LabelDb n → Op (PEquiv (NonC n c) (NonC n c)))
    (x : Lbl n) (c : Color) (D : WDb n) : Op (WDb n) :=
  match (D.1.symm x).bind fun u => weldPort u c with
  | some (s, a) => onWeld c (κ c s a D.1)
  | none => 1

/-- The edge compression `C_E` (eq. (54), p. 13) built from local weld compressions `loc c s a P`
(color, side of the source leaf, its index, the label database): `C^{W_c}_u` at a left leaf,
`F^{W_c} C^{W_c}_u F^{W_c}` at a right leaf (compression of the flipped database). -/
noncomputable def edgeComp
    (loc : (c : Color) → Bool → NonC n c → LabelDb n → Op (PEquiv (NonC n c) (NonC n c))) :
    Op (WQ n × WDb n) :=
  colCtrl fun q D =>
    edgeLocal (fun c s a P => if s then flip * loc c s a P * flip else loc c s a P) q.1 q.2.1 D

/-- The label compression `C_L` (eq. (55), p. 13) built from local label compressions: with
`u = P^{-1}(x)` and `v = N^W_c(u)`, the operator `C^P_v ⊗ 1_W` if `u ≠ ⊥` and `v ≠ ⊥`, the
identity otherwise. -/
noncomputable def labelComp (loc : Vert n → Op (LabelDb n)) : Op (WQ n × WDb n) :=
  colCtrl fun q D =>
    match (D.1.symm q.1).bind fun u => nbr D.2 q.2.1 u with
    | some v => onLabel (loc v)
    | none => 1

/-- The purified lookup `wP` on the database (eq. (53), p. 12). -/
noncomputable def wP : Op (WQ n × WDb n) := lookupOp fun D : WDb n => D

/-- `wC := C_E C_L` (eq. (56), Definition 3.3, p. 13). -/
noncomputable def wC : Op (WQ n × WDb n) :=
  edgeComp (fun _ _ a _ => compress a) * labelComp compress

/-- The compressed welded tree oracle `cwO := wC · wP · wC†` (eq. (56), Definition 3.3, p. 13). -/
noncomputable def cwO : Op (WQ n × WDb n) := wC * wP * dag wC

/-- The sanitized welded compression `wC̄ := C̄_E C̄_L`: (54), (55) with each local `C` replaced by
the sanitized `C̄` of Definition 2.2 (eq. (57), p. 13). -/
noncomputable def wCbar : Op (WQ n × WDb n) :=
  edgeComp (fun _ _ a _ => sanCompress a) * labelComp sanCompress

/-- The sanitized compressed welded tree oracle `cwO̅ := wC̄ · wP · wC̄†` (eq. (57), p. 13). -/
noncomputable def cwObar : Op (WQ n × WDb n) := wCbar * wP * dag wCbar

open Classical in
/-- The eligible weld partners of a source leaf on side `s` that are not yet labeled in `P`: the
non-`c` leaves `a'` of the opposite side with `P(a') = ⊥` (p. 20). -/
noncomputable def unlabeledPartners (c : Color) (s : Bool) (P : LabelDb n) :
    Finset (NonC n c) :=
  Finset.univ.filter fun a' => P (leafV n (!s) a'.1) = none

/-- The protected sanitized welded compression `wĈ` (Section 4, p. 20): the sanitized `wC̄` whose
weld compression uses, as its non-`⊥` vector, the uniform superposition over the eligible opposite
endpoints that are not yet labeled in `P` (the restricted compression of Lemma 2.4 with
`S_{u,W} =` unlabeled eligible partners; when that set is exhausted the block is left fixed). -/
noncomputable def wChat : Op (WQ n × WDb n) :=
  edgeComp (fun c s a P => sanCompressIn (fun _ => unlabeledPartners c s P) a) *
    labelComp sanCompress

/-! ### Initialization and the compressed experiments -/

variable {s : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The forward label lookup into input register `i` for the vertex `v`:
`|ℓ⟩|P, W⟩ ↦ |ℓ[i ↦ ℓ_i ⊕ P(v)]⟩|P, W⟩` if `v ∈ Dom(P)`, the identity otherwise (the `P₀`
branch of `ciO` for the label injection). -/
noncomputable def initLookup (i : Fin s) (v : Vert n) : Op ((Fin s → Lbl n) × WDb n) :=
  basisMap fun a =>
    (match a.2.1 v with
      | some y => Function.update a.1 i (bxor (a.1 i) y)
      | none => a.1, a.2)

/-- The ordinary compressed forward label query `C^P_v P₀ (C^P_v)†` writing `P(v)` into input
register `i` (initialization, p. 13). -/
noncomputable def initQuery (i : Fin s) (v : Vert n) : Op ((Fin s → Lbl n) × WDb n) :=
  onDb (onLabel (compress v)) * initLookup i v * dag (onDb (onLabel (compress v)))

/-- The sanitized compressed forward label query `C̄^P_v P₀ (C̄^P_v)†` (the forward branch of
`ciO̅`, eq. (25)) writing `P(v)` into input register `i`. -/
noncomputable def initQueryBar (i : Fin s) (v : Vert n) : Op ((Fin s → Lbl n) × WDb n) :=
  onDb (onLabel (sanCompress v)) * initLookup i v * dag (onDb (onLabel (sanCompress v)))

/-- The state of the input registers and the database after the `s` initialization queries
`i = 0, 1, …, s − 1`, from all-zero input registers and the empty database. -/
noncomputable def initState (Qi : Fin s → Vert n → Op ((Fin s → Lbl n) × WDb n))
    (vs : Fin s → Vert n) : Hil ((Fin s → Lbl n) × WDb n) :=
  (List.finRange s).foldl (fun φ i => Qi i (vs i) φ) (ket ((fun _ => fun _ => false), emptyDb n))

/-- The joint start vector `|init⟩ ⊗ φ` on (query registers, input registers, workspace) and the
database. -/
noncomputable def startVec (init : Hil (WQ n × W)) (φ : Hil ((Fin s → Lbl n) × WDb n)) :
    Hil (WReg n s W × WDb n) :=
  WithLp.toLp 2 fun a => init (a.1.1, a.1.2.2) * φ (a.1.2.1, a.2)

/-- The joint state after `q` queries to `cwO`, with compressed initialization of the labels of
the specified vertices `vs` (Lemma 3.4, Lemma 4.2). -/
noncomputable def cwState (A : WAlg n s W) (vs : Fin s → Vert n) (q : ℕ) :
    Hil (WReg n s W × WDb n) :=
  run A.U cwO (startVec A.init (initState initQuery vs)) q

/-- The (subnormalized) joint state after `q` queries to `cwO̅`, with sanitized initialization
(Corollary 3.5). -/
noncomputable def cwObarState (A : WAlg n s W) (vs : Fin s → Vert n) (q : ℕ) :
    Hil (WReg n s W × WDb n) :=
  run A.U cwObar (startVec A.init (initState initQueryBar vs)) q

end WeldedTreeLB


