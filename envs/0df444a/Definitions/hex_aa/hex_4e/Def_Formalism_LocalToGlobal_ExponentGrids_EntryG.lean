-- Prove2me | Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
-- name    : Formalism_LocalToGlobal_ExponentGrids_EntryG
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:53:23.161017+00:00
-- url     : https://prove2.me/theorems/aa4eaae1-456d-57f5-813d-7a1c1818108a
-- title:
--   Entry G
-- statement:
--   Definitions and structural lemmas for Entry G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
namespace Formalism.L2.AtG.EntryG
open Formalism.L2.Col (Fields Sp HomE homAt divLat IsSdLat)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh (KerStd SplitS JetAtSplit IsQInt GAt)
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
section Terms
variable {X : Fields} {p : ℕ} [Fact p.Prime] {a b : ℕ}
structure Term (X : Fields) (p : ℕ) [Fact p.Prime] (a b : ℕ) where

  coef : ℂ_[p]

  scal : X.K

  xi : X.K

  S : Finset (HeightOneSpectrum (𝓞 X.E))

  N : Submodule (𝓞 X.E) (Sp X.E a)

  N' : Submodule (𝓞 X.E) (Sp X.E b)

  c' : ℕ

  x : HomE X.E a b

  m : DVar X.Tau a b →₀ ℕ
def Term.val (A : Amb X) (ι : ℂ ≃+* ℂ_[p]) (T : Term X p a b) : ℂ_[p] :=
  T.coef * ι (A.σ₀ T.scal) * ι (A.σ₀ T.xi) * ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))
def Term.Ok (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0) (ι : ℂ ≃+* ℂ_[p])
    (ϖ : ℂ) (pE : 𝓞 X.E) (D : ℕ) (e : ℝ) (T : Term X p a b) : Prop :=
  ‖T.coef‖ ≤ 1 ∧ ‖ι (A.σ₀ T.scal)‖ ≤ 1 ∧ ‖ι (A.σ₀ T.xi)‖ ≤ ‖(p : ℂ_[p])‖ ^ e ∧
  KerStd A T.N T.N' a₀ b₀ c₀ ha hd lam hlam p ι ∧ IsSdLat T.N ∧ IsSdLat T.N' ∧ A.LaHyp a b T.S ∧ SplitS A T.S p ϖ pE ∧
  0 < T.c' ∧ ¬ p ∣ T.c' ∧ T.x ∈ divLat T.c' (homAt T.S T.N T.N') ∧ T.m.degree = D
def IsEntryG (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0) (ι : ℂ ≃+* ℂ_[p])
    (ϖ : ℂ) (pE : 𝓞 X.E) (D : ℕ) (e : ℝ) (a b : ℕ) (y : ℂ_[p]) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Term X p a b), y = ∑ k, (T k).val A ι ∧ ∀ k, (T k).Ok A a₀ b₀ c₀ ha hd lam hlam ι ϖ pE D e
end Terms
section Place
variable {X : Fields}
def EntryG (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0) (ϖ : ℂ) (pE : 𝓞 X.E)
    {Bs : DefBase X.K} {Df : DefSide Bs} (Dc : DefCols Df) (u : Dc.Mem) (t : Bs.Tup) (Nu : Submodule (𝓞 X.K) (Fin (Dc.a u) → X.K))
    (w : HeightOneSpectrum (𝓞 X.K)) (g : ℕ) [Fact g.Prime] (Dg : Bs.J → ℕ) (ab : Bs.J → ℕ × ℕ) (e : Bs.J → ℝ) : Prop :=
  ∃ (ι : ℂ ≃+* ℂ_[g]) (Y : PathData X.K g Bs.J (Fin (Dc.a u) → X.K) (Fin (Df.nV t) → X.K)) (D : ℕ) (j1 : Bs.J),
    EmbAt w g ((ι : ℂ →+* ℂ_[g]).comp A.σ₀) ∧
    IsExpansion Y ((ι : ℂ →+* ℂ_[g]).comp A.σ₀) (Dc.Pt u t) (Nu : Set (Fin (Dc.a u) → X.K)) (Df.Mt t : Set (Fin (Df.nV t) → X.K)) ∧
    ColsInt Y w (Nu : Set (Fin (Dc.a u) → X.K)) ∧ RowsInt Y w (Df.Mt t : Set (Fin (Df.nV t) → X.K)) ∧
    LastInt Y ∧ UnitsInt Y ∧ StabDvd Y D j1 ∧ ¬ g ∣ D ∧
    ∀ π j, IsEntryG A a₀ b₀ c₀ ha hd lam hlam ι ϖ pE (Dg j) (e j) (ab j).1 (ab j).2 (Y.e π j)
end Place
section Record
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Indef
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
def EntryGRec (hX : X.Ok) {Bs : DefBase X.K} (Df : DefSide Bs) {P : LevFam X.E X.K Rk.r Pr.vGs}
    (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K)) {m2 : ℕ} {Gc : ChGlob X Rk.m} (mu : Bs.Tup → Tup X.F X.E X.K Sg)
    (cst : ∀ t, LocCst X (rowSG Pr sel (mu t))) (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K)))
    (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) Gc m2) (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word)
    (b : ∀ t, Mem → (L t).β (m2 + 1)) (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (Am : Amb X) (hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (L t) Am (wd x) m2 (b t x) (hY t x) P)
    (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok) (ev : ∀ t, (Fin (Df.nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P)
    (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < Am.d) (lam : ℂ) (hlam : lam ≠ 0) (ϖ : ℂ) (pE : 𝓞 X.E)
    (u : Mem) (t : Bs.Tup) (Nu : Submodule (𝓞 X.K) (Fin (ramDim W Ch hX (wd u)) → X.K)) (w : HeightOneSpectrum (𝓞 X.K))
    (g : ℕ) [Fact g.Prime] (Dg : Bs.J → ℕ) (ab : Bs.J → ℕ × ℕ) (e : Bs.J → ℝ) : Prop :=
  EntryG Am a₀ b₀ c₀ ha hd lam hlam ϖ pE (colFace hX Df Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF ev) u t Nu w g
    Dg ab e
end Record
end Formalism.L2.AtG.EntryG


