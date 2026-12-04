-- Prove2me | Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:57.857472+00:00
-- url     : https://prove2.me/theorems/08ac0e3f-ffe7-5437-bf09-ef5a0e66e8ba
-- title:
--   Normal Form Inclusion
-- statement:
--   Definitions and structural lemmas for Normal Form Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/NormalFormInclusion.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section Lattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def nfVec (q : ℕ) (n c : ℕ) (ex : Fin c → ℤ) (z : Sp E n) (i : Fin c) : Sp E (n + c) :=
  ((q : E) ^ ex i) • (Loc.eN E (n + c) (n + i.1) + if i.1 = 0 then Loc.inX E n c z else 0)
def nfLat (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (n c : ℕ) (ex : Fin c → ℤ) (z : Sp E n) : Submodule (𝓞 E) (Sp E (n + c)) :=
  (stdAt E n P).map ((Loc.inX E n c).restrictScalars (𝓞 E)) ⊔
    (stdAt E c P).map ((Fintype.linearCombination E (nfVec q n c ex z)).restrictScalars (𝓞 E))
end Lattice
variable {X : Fields} {R : Ranks}
def NF (Pr : Primes X) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (h : AutY X R j) : Prop :=
  ∃ (ex : Fin (cOf R j) → ℤ) (z : Sp X.E (R.N j)),
    (∀ i, -(j : ℤ) ≤ ex i ∧ ex i ≤ 0) ∧
    z ∈ stdAt X.E (R.N j) P ∧
    gmap h (lamYat (Pr := Pr) (R := R) j P) = nfLat P (qOf P) (R.N j) (cOf R j) ex z
def NFIncl (X : Fields) (Pr : Primes X) (R : Ranks) : Prop :=
  ∀ (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs → ∀ h : AutY X R j, NF Pr j P h →
    ∀ k ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P),
      lamYat (Pr := Pr) (R := R) j P ≤ gmap (h * k : AutY X R j) (lamYat (Pr := Pr) (R := R) j P) ∧
      ∀ x ∈ lamYat (Pr := Pr) (R := R) j P, ((qOf P : X.E) ^ j) • (h * k : AutY X R j) x ∈ lamYat (Pr := Pr) (R := R) j P
section Chain
variable {Pr : Primes X} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def PsiReads (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) : Prop :=
  ∃ d : ℕ,
    (∀ x y : X.E, IntAt P.1 ((qOf P.1 : X.E) ^ d * x) → IntAt P.1 ((qOf P.1 : X.E) ^ d * y) →
      cst.psi P (x + y) = cst.psi P x * cst.psi P y) ∧
    ∀ x ∈ lamYat (Pr := Pr) (R := R) j P.1, ((qOf P.1 : X.E) ^ d) • h x ∈ lamYat (Pr := Pr) (R := R) j P.1
def RepExists : Prop :=
  cst.Ok → ∀ i : ℕ, i + 1 ≤ R.m - 2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → DegOne P.1 →
    ∀ hal : AutY X R i, NF Pr i P.1 hal →
    ∀ h h₁ : AutY X R (i + 1), SameDC (Pr := Pr) cst.sharp (i + 1) P.1 h h₁ → PsiReads sel mu cst (i + 1) P h₁ →
      FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h₁ →
      ∃ h' : AutY X R (i + 1), SameDC (Pr := Pr) cst.sharp (i + 1) P.1 h h' ∧ NF Pr (i + 1) P.1 h'
def IdxNF (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m - 2 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → NF Pr j P.1 (L.h j b P)
def ChoiceExists : Prop :=
  (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → DegOne P.1) →
  ∀ (G : ChGlob X R.m) (m2 : ℕ) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))), L.Ok Ch sel mu cst G m2 →
    ∃ (h' : ∀ j, L.β j → rowSG Pr sel mu → AutY X R j)
      (lq : ∀ j, L.β j → LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))) (A₀ B₀ : ℕ),
      (∀ j b P, SameDC (Pr := Pr) cst.sharp j P.1 (L.h j b P) (h' j b P)) ∧
      (∀ j b (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → h' j b P = L.h j b P) ∧
      IdxNF sel mu { L with h := h', levQ := lq } ∧
      ∀ A' B' : ℕ, A₀ ≤ A' → B₀ ≤ B' →
        ChIdx.Ok Ch sel mu { cst with A := A', B := B' } { L with h := h', levQ := lq } G m2
end Chain
def NormalFormAtQ : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks), NFIncl X Pr R ∧
    ∀ (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S)
      (cst : LocCst X (rowSG Pr sel mu)), RepExists Ch sel mu cst ∧ ChoiceExists Ch sel mu cst
end GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion


