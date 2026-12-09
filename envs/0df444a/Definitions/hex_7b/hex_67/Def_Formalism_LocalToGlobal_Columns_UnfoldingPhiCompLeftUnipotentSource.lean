-- Prove2me | Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
-- name    : Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T18:51:44.055978+00:00
-- url     : https://prove2.me/theorems/7b677033-9194-5d72-932d-93702a962817
-- title:
--   Unfolding Phi Comp Left Unipotent Source
-- statement:
--   Definitions and structural lemmas for Unfolding Phi Comp Left Unipotent Source, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section PhiQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
end PhiQ
section Om
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
end Om
section Cov
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
def XiCovTgtQ (i : ℕ) (w : rowSG Pr sel mu) (hal : AutY X R i) (hbe : AutY X R (i + 1)) : Prop :=
  ∀ r' ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) w.1) hbe, ∀ c' ∈ GLint X.E (R.N (i + 1)) w.1,
    (∀ x, r' (Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) (c' x)) →
    ∀ y : HomE X.E (R.N i) (R.N (i + 1)),
      Loc.E1 (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1)) (cst.psi w) (LocE.valsQ X.E (qOf w.1) cst.A cst.B)
          (((qOf w.1 : X.K) ^ cst.B)⁻¹) (fun x => omPhi Ch sel mu cst i w hal hbe (r'.toLinearMap ∘ₗ x)) y =
        cst.psi w (Loc.n1Arg r') * E1at Ch sel mu cst i w hal hbe (c'.toLinearMap ∘ₗ y)
def XiCovSrcQ (i : ℕ) (w : rowSG Pr sel mu) (hal : AutY X R i) (hbe : AutY X R (i + 1)) : Prop :=
  ∀ r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i w.1) hal, ∀ c ∈ GLint X.E (R.N i) w.1,
    (∀ x, r (Loc.inX X.E (R.N i) (cOf R i) x) = Loc.inX X.E (R.N i) (cOf R i) (c x)) →
    ∀ y : HomE X.E (R.N i) (R.N (i + 1)),
      Loc.E1 (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1)) (cst.psi w) (LocE.valsQ X.E (qOf w.1) cst.A cst.B)
          (((qOf w.1 : X.K) ^ cst.B)⁻¹) (fun x => omPhi Ch sel mu cst i w hal hbe (x ∘ₗ r.toLinearMap)) y =
        cst.psi w (Loc.n1Arg r) * E1at Ch sel mu cst i w hal hbe (y ∘ₗ c.toLinearMap)
variable {Ch sel mu cst}
end Cov
section Gen
def TruncatedUnfoldingChangeOfVarsTarget : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (K : Type) [Field K] (n' c' n c : ℕ), c' = c + 1 →
    (qOf P).Prime → ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → ∀ (psi : E → K) (D a b e : ℕ),
    (∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → psi (x + y) = psi x * psi y) →
    (∀ x : E, IntAt P x → psi x = 1) → ∀ Ψ : Loc.SF E K (n' + c') (n + c),
    (∀ x, Ψ x ≠ 0 → ∀ s l, IntAt P ((qOf P : E) ^ a * x (Pi.single s 1) l)) → a ≤ D →
    (∀ x z, (∀ s l, IntAt P (((qOf P : E) ^ b)⁻¹ * z (Pi.single s 1) l)) → Ψ (x + z) = Ψ x) →
    ∀ r ∈ Loc.R1 E n c, ∀ g ∈ GLint E n P, (∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) →
    (∀ s l, IntAt P ((qOf P : E) ^ e * r (Pi.single s 1) l)) → (∀ s l, IntAt P ((qOf P : E) ^ e * r⁻¹ (Pi.single s 1) l)) → e ≤ D →
    ∀ A B : ℕ, a + (c + 1) * e ≤ A → b ≤ B → 1 ≤ B → ∀ (wt : K) (y : HomE E n' n),
      Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi (LocE.valsQ E (qOf P) A B) wt (fun x => Ψ (r.toLinearMap ∘ₗ x)) y =
        psi (Loc.n1Arg r) * Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi (LocE.valsQ E (qOf P) A B) wt Ψ (g.toLinearMap ∘ₗ y)
def TruncatedUnfoldingChangeOfVarsSource : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (K : Type) [Field K] (n' c' n c : ℕ), c' = c + 1 →
    (qOf P).Prime → ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → ∀ (psi : E → K) (D a b e : ℕ),
    (∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → psi (x + y) = psi x * psi y) →
    (∀ x : E, IntAt P x → psi x = 1) → ∀ Ψ : Loc.SF E K (n' + c') (n + c),
    (∀ x, Ψ x ≠ 0 → ∀ s l, IntAt P ((qOf P : E) ^ a * x (Pi.single s 1) l)) → a ≤ D →
    (∀ x z, (∀ s l, IntAt P (((qOf P : E) ^ b)⁻¹ * z (Pi.single s 1) l)) → Ψ (x + z) = Ψ x) →
    ∀ r ∈ Loc.R1 E n' c', ∀ g ∈ GLint E n' P, (∀ x, r (Loc.inX E n' c' x) = Loc.inX E n' c' (g x)) →
    (∀ s l, IntAt P ((qOf P : E) ^ e * r (Pi.single s 1) l)) → (∀ s l, IntAt P ((qOf P : E) ^ e * r⁻¹ (Pi.single s 1) l)) → e ≤ D →
    ∀ A B : ℕ, a + (c + 1) * e ≤ A → b ≤ B → 1 ≤ B → ∀ (wt : K) (y : HomE E n' n),
      Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi (LocE.valsQ E (qOf P) A B) wt (fun x => Ψ (x ∘ₗ r.toLinearMap)) y =
        psi (Loc.n1Arg r) * Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi (LocE.valsQ E (qOf P) A B) wt Ψ (y ∘ₗ g.toLinearMap)
end Gen
section Close
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
end Close
end Formalism.L2.Col


