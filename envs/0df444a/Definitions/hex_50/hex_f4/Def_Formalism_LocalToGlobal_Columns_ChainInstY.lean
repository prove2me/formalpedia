-- Prove2me | Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
-- name    : Formalism_LocalToGlobal_Columns_ChainInstY
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:35.127805+00:00
-- url     : https://prove2.me/theorems/50f41ab0-1abb-5e6b-b31e-d15da975c9af
-- title:
--   Chain Inst Y
-- statement:
--   Definitions and structural lemmas for Chain Inst Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInstY.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Lift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def Deco.IsLift (d : Deco E n ST SG) (w : SG) (f : Sp E n ≃ₗ[E] Sp E n) : Prop :=
  (∀ x, f x ∈ d.at w.1 ↔ x ∈ stdAt E n w.1) ∧ ∀ x ∈ stdAt E n w.1, d.be w (f x) = redV w.1 x
def Deco.HasLift (d : Deco E n ST SG) (w : SG) : Prop := ∃ f, d.IsLift w f
end Lift
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
open Classical in

def PhiTopG (sharp : Bool) (i j n : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) : Loc.SF X.E X.K (R.N i + cOf R i) ((n - 1) + 0) :=
  if P ∈ Pr.vGs then
    (if sharp then LocE.PhiGS (qOf P) (psi0P Ch P) (chiP Ch P) R.k R.rS R.r R.t j (cOf R i) (R.N i) 0 (n - 1)
      else LocE.PhiG (qOf P) (psi0P Ch P) (chiP Ch P) false R.k R.r R.t j (cOf R i) (R.N i) 0 (n - 1))
  else LocE.PhiQ (qOf P) (resChar (mu : Chr X.F X.E X.K) P) R.k R.r (cOf R i) (R.N i) 0 (n - 1)
def prXpG (E : Type) [Field E] (n : ℕ) : Sp E n →ₗ[E] Sp E ((n - 1) + 0) :=
  LinearMap.funLeft E E fun i : Fin ((n - 1) + 0) => (⟨i.1, by have := i.2; omega⟩ : Fin n)
open Classical in

def frsG {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (p : DecoF X.E n ST Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) :
    Frs X.E n (rowSG Pr sel mu) := fun P =>
  if h : P.1 ∈ Pr.vGs then p.deco.1.liftFr ⟨P.1, h⟩ else p.fr ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩
def XiTopG {u : Pr.Word} (i j n : ℕ) (p : ChPt (R := R) sel mu u i) (Y : Set (Sp X.E (R.N i)))
    (p' : DecoF X.E n (Pr.vT u) Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (x : HomE X.E (R.N i) n) : X.K :=
  phiT X.K p.deco.1 p'.deco.1 x *
    ∏ P : rowSG Pr sel mu,
      PhiTopG Ch mu cst.sharp i j n P.1 (prXpG X.E n ∘ₗ inFr (frsF sel mu p P) (frsG sel mu p' P) x ∘ₗ
          LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R i))) *
        ftY sel mu cst P (atNL X.E n (n - 1) ∘ₗ inFr (frsF sel mu p P) (frsG sel mu p' P) x) ((frsF sel mu p P).symm (repY Y))
def XiTop {u : Pr.Word} (i : ℕ) (p : ChPt (R := R) sel mu u i) (Y : Set (Sp X.E (R.N i))) (p' : ChPt (R := R) sel mu u (i + 1))
    (x : HomE X.E (R.N i) (R.N (i + 1))) : X.K :=
  XiTopG Ch sel mu cst i (i + 1) (R.N (i + 1)) p Y p' x
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
open Classical in

def cpTopK (i : ℕ) (p : ChPt (R := R) sel mu u i) (Y : Set (Sp X.E (R.N i))) (p' : ChPt (R := R) sel mu u (i + 1)) :
    (colValF W sel mu u i).V →ₗ[X.K] (colValF W sel mu u (i + 1)).V :=
  if Y ∈ ybSet sel mu cst p.deco.1.N then
    kerOf (T.th i) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p)
      p'.deco.1.N (frsF sel mu p') (XiTop Ch sel mu cst i p Y p')
  else 0
end Top
section LiftEx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end LiftEx
section Cmp
open Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
open Classical in

def cpTopM {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1))))
    (p' : DecoF X.E (R.N R.m) (Pr.vT u) Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) :
    (colValF W sel mu u (m2 + 1)).V →ₗ[X.K] (colVal W u R.m (Pr.vT u) (rowSG Pr sel mu)).V :=
  if Y ∈ ybSet sel mu cst p.deco.1.N then
    kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p)
      p'.deco.1.N (frsG sel mu p') (XiTopG Ch sel mu cst (m2 + 1) R.m (R.N R.m) p Y p')
  else 0
def XiTopTil (m2 : ℕ) (u : Pr.Word) : Prop :=
  ∀ (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (d : RowPt Pr R sel mu)
    (p' : DecoF X.E (R.N R.m) (Pr.vT u) Pr.vGs (QE sel (mu : Chr X.F X.E X.K))), p'.deco = tilC sel mu u d →
    Y ∈ ybSet sel mu cst p.deco.1.N →
      XiTopG Ch sel mu cst (m2 + 1) R.m (R.N R.m) p Y p' = XiCpl2 Ch sel mu cst m2 p Y d
end Cmp
def XiTopTilRef : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E))
    (S : Set ℕ) (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ) (u : Pr.Word), X.Ok → Pr.Ok → cst.Ok →
    R.m = m2 + 2 → (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) → (∀ w : Pr.vGs, Pr.piT u ∉ w.1.asIdeal) → XiTopTil Ch sel mu cst m2 u
end Formalism.L2.Col


