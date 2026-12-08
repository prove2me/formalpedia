-- Prove2me | Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
-- name    : Formalism_LocalToGlobal_Columns_ChainTwOk
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T04:09:33.389715+00:00
-- url     : https://prove2.me/theorems/97e27db7-1c03-51d8-9787-3c00f0defcb0
-- title:
--   Chain Tw Ok
-- statement:
--   Definitions and structural lemmas for Chain Tw Ok, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
section TwOkG
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
end TwOkG
section TwLat
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end TwLat
section TwOk
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
variable (X) in

def TwDegOne (P : HeightOneSpectrum (𝓞 X.E)) : Prop := (qOf P).Prime ∧ ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2
variable (X Pr R) in

def TwFinQ (sharp : Bool) : Prop :=
  ∀ (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs → TwDegOne X P →
    {D : Quotient (twSetoid (Pr := Pr) (R := R) sharp j P) | ∃ h, Quotient.mk _ h = D ∧ TwBdd (Pr := Pr) j P h}.Finite
def TwNormDC (m2 : ℕ) : Prop :=
  ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1 → ∀ (hal : AutY X R i) (h : AutY X R (i + 1)),
    TwBdd (Pr := Pr) i P.1 hal → TwNF (Pr := Pr) i P.1 hal →
    TwBdd (Pr := Pr) (i + 1) P.1 h → FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h →
    ∃ h', SameDC (Pr := Pr) cst.sharp (i + 1) P.1 h h' ∧ TwBdd (Pr := Pr) (i + 1) P.1 h' ∧ TwNF (Pr := Pr) (i + 1) P.1 h' ∧
      prCat (Pr := Pr) cst.sharp (i + 1) P.1 h' ≤ GLint X.E (R.N (i + 1)) P.1 ∧ FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h'
def TwChrQ (m2 : ℕ) : Prop :=
  (∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1 → ∀ (hal : AutY X R i) (h : AutY X R (i + 1)),
    TwBdd (Pr := Pr) i P.1 hal → TwNF (Pr := Pr) i P.1 hal →
    TwBdd (Pr := Pr) (i + 1) P.1 h → TwNF (Pr := Pr) (i + 1) P.1 h → prCat (Pr := Pr) cst.sharp (i + 1) P.1 h ≤ GLint X.E (R.N (i + 1)) P.1 →
      FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h → TwChrOk Ch sel mu cst (i + 1) P h) ∧
  ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1 → TwChrOk Ch sel mu cst (m2 + 1) P 1
def TwZeroQ : Prop :=
  ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → GLint X.E (R.N 0) P.1 ≤ prCat (Pr := Pr) cst.sharp 0 P.1 1 ∧
    ∀ r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp 0 P.1) 1, chiInv Ch sel mu cst 0 P 1 r = 1
structure TwCstQ (G : ChGlob X R.m) : Prop where
  psi_add : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ x y : X.E, IntAt P.1 ((qOf P.1 : X.E) ^ (2 * R.m) * x) →
    IntAt P.1 ((qOf P.1 : X.E) ^ (2 * R.m) * y) →
      twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) (x + y) = twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) x * twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) y
  psi_int : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ x : X.E, IntAt P.1 x → twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) x = 1
  psi_ne : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) ((qOf P.1 : X.E)⁻¹) ≠ 1
  sq_sq : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → twSqrt P.1 ^ 2 = (qOf P.1 : X.K)
  weil : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ (a : X.E) (b : ℤ), IntAt P.1 ((qOf P.1 : X.E) ^ (2 * R.m) * a) →
    IntAt P.1 (G.xi0 * a - (b : X.E) / (qOf P.1 : X.E) ^ (2 * R.m)) →
      G.σ₀ (twPsiQ G.σ₀ G.xi0 P.1 (2 * R.m) a) = Complex.exp (2 * Real.pi * Complex.I * b / (qOf P.1 : ℂ) ^ (2 * R.m))
  xi0 : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → IntAt P.1 G.xi0 ∧ redP P.1 G.xi0 ≠ 0
structure TwAnQ (m2 : ℕ) : Prop where
  deep : ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs →
    ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)), TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe →
      E1at Ch sel mu { cst with A := A', B := B' } i P hal hbe = E1at Ch sel mu cst i P hal hbe
  psiSupp : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ hal : AutY X R m2, TwBdd (Pr := Pr) m2 P.1 hal →
    ∀ (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))), PsiAt Ch sel mu cst m2 P hal x₀ y' ≠ 0 →
      ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * y' i)
  psiInv : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ hal : AutY X R m2, TwBdd (Pr := Pr) m2 P.1 hal →
    ∀ (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' z : Sp X.E (R.N (m2 + 1))), (∀ i, IntAt P.1 (((qOf P.1 : X.E) ^ cst.M)⁻¹ * z i)) →
      PsiAt Ch sel mu cst m2 P hal x₀ (y' + z) = PsiAt Ch sel mu cst m2 P hal x₀ y'
  xiSupp : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)),
    TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe → ∀ x : HomE X.E (R.N i) (R.N (i + 1)),
      XiAt Ch sel mu cst i P hal hbe x ≠ 0 → ∀ s l, IntAt P.1 ((qOf P.1 : X.E) ^ cst.A * x (Pi.single s 1) l)
  xiInv : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)),
    TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe → ∀ x z : HomE X.E (R.N i) (R.N (i + 1)),
      (∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ cst.B)⁻¹ * z (Pi.single s 1) l)) →
        XiAt Ch sel mu cst i P hal hbe (x + z) = XiAt Ch sel mu cst i P hal hbe x
  psiSuppX : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ hal : AutY X R m2, TwBdd (Pr := Pr) m2 P.1 hal →
    ∀ (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))), PsiAt Ch sel mu cst m2 P hal x₀ y' ≠ 0 →
      ∀ s l, IntAt P.1 ((qOf P.1 : X.E) ^ cst.A * x₀ (Pi.single s 1) l)
  psiInvX : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∀ hal : AutY X R m2, TwBdd (Pr := Pr) m2 P.1 hal →
    ∀ (x₀ z : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))),
      (∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ cst.B)⁻¹ * z (Pi.single s 1) l)) →
        PsiAt Ch sel mu cst m2 P hal (x₀ + z) y' = PsiAt Ch sel mu cst m2 P hal x₀ y'
variable {Ch sel mu cst}
end TwOk
end Formalism.L2.Col


