-- Prove2me | Definitions.hex_d6.hex_f5.Def_Formalism_LocalToGlobal_Columns_XiRef
-- name    : Formalism_LocalToGlobal_Columns_XiRef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:22:27.898484+00:00
-- url     : https://prove2.me/theorems/d6f520b0-ae3d-5131-b0f8-0b17288b576a
-- title:
--   Xi Ref
-- statement:
--   Definitions and structural lemmas for Xi Ref, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiRef.lean

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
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
section Yb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def Deco.yOf (d : Deco E n ST SG) (v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) : Set (Sp E n) :=
  {z | ∀ w : SG, (qOf w.1 : E) • z ∈ d.at w.1 ∧ d.be w ((qOf w.1 : E) • z) = v w}
def Deco.y0 (d : Deco E n ST SG) (k : ℕ) : Set (Sp E n) := d.yOf fun w => Loc.eN (𝓞 E ⧸ w.1.asIdeal) n k
end Yb
section Ref
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {sel mu} in

def liftQ (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (p : DecoSet X.E n ST SG) :
    DecoF X.E n ST SG (QE sel (mu : Chr X.F X.E X.K)) :=
  ⟨(p, fun _ => 1), fun P _ => absurd (hQ ▸ P.2 : P.1 ∈ (∅ : Finset (HeightOneSpectrum (𝓞 X.E)))) (Finset.notMem_empty _)⟩
def XiRef {u : Pr.Word} (m2 : ℕ) (al : ∀ j, j ≤ m2 + 1 → L.β j) (i : ℕ) (p : ChPt (R := R) sel mu u i) (p' : ChPt (R := R) sel mu u (i + 1))
    (x : HomE X.E (R.N i) (R.N (i + 1))) : X.K :=
  if h : i < m2 then XiEntry Ch sel mu cst L i (al i (by omega)) (al (i + 1) (by omega)) p p' x
  else if h' : i = m2 then XiCpl1 Ch sel mu cst L i (al i (by omega)) p p' (p'.deco.1.y0 R.k) x
  else if i = m2 + 1 then XiTop Ch sel mu cst i p (p.deco.1.y0 R.k) p' x
  else 0
def refK {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (al : ∀ j, j ≤ m2 + 1 → L.β j) (i : ℕ) (p : ChPt (R := R) sel mu u i) (p' : ChPt (R := R) sel mu u (i + 1)) :
    (colValF W sel mu u i).V →ₗ[X.K] (colValF W sel mu u (i + 1)).V :=
  kerOf (T.th i) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p)
    p'.deco.1.N (frsF sel mu p') (XiRef Ch sel mu cst L m2 al i p p')
end Ref
end Formalism.L2.Col


