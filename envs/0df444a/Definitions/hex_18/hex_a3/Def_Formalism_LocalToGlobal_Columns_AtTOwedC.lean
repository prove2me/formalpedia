-- Prove2me | Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
-- name    : Formalism_LocalToGlobal_Columns_AtTOwedC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:03:52.142765+00:00
-- url     : https://prove2.me/theorems/18a38f25-02e9-53b9-bbed-d648513e0ab4
-- title:
--   At TOwed C
-- statement:
--   Definitions and structural lemmas for At TOwed C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
section Res
variable {A : Type} [CommRing A] [Finite A] {p : ℕ}
def owedC_res (hp : p.Prime) (h : Nat.card A = p) : A ≃+* ZMod p :=
  letI := Fintype.ofFinite A
  (ZMod.ringEquivOfPrime A hp (by rw [← Nat.card_eq_fintype_card]; exact h)).symm
variable {K : Type} [Field K]
def owedC_chr (hp : p.Prime) (h : Nat.card A = p) {ζ : K} (hζ : ζ ^ p = 1) : AddChar A K :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  (AddChar.zmodChar p hζ).compAddMonoidHom (owedC_res hp h).toAddEquiv.toAddMonoidHom
end Res
section Chars
variable {X : Fields} {Pr : Primes X}
theorem card_quotient_eq_prime (hPr : Pr.Ok) (u : Pr.Word) (P : {P // P ∈ Pr.vT u}) :
    Nat.card (𝓞 X.E ⧸ P.1.asIdeal) = Pr.T u := by
  rw [← hPr.vT_norm u P.1 P.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]
def CharT.ofRootMul (hPr : Pr.Ok) (ζ : Pr.Word → X.K) (hζ : ∀ u, ζ u ^ Pr.T u = 1)
    (x : ∀ (u : Pr.Word) (P : {P // P ∈ Pr.vT u}), 𝓞 X.E ⧸ P.1.asIdeal) : CharT X Pr where
  psiT u P := AddChar.mulShift (owedC_chr (hPr.T_prime u) (card_quotient_eq_prime hPr u P) (hζ u)) (x u P)
def CharT.ofRoot (hPr : Pr.Ok) (ζ : Pr.Word → X.K) (hζ : ∀ u, ζ u ^ Pr.T u = 1) : CharT X Pr :=
  CharT.ofRootMul hPr ζ hζ fun _ _ => 1
end Chars
section Weil
variable {X : Fields} {Pr : Primes X}
def CharT.WeilTied (Ps : CharT X Pr) (σ₀ : X.K →+* ℂ) (xi0 : X.E) : Prop :=
  ∀ (u : Pr.Word) (P : {P // P ∈ Pr.vT u}) (a b : ℤ),
    redP P.1 xi0 * (a : 𝓞 X.E ⧸ P.1.asIdeal) = (b : 𝓞 X.E ⧸ P.1.asIdeal) →
      σ₀ (Ps.psiT u P (a : 𝓞 X.E ⧸ P.1.asIdeal)) = Complex.exp (2 * Real.pi * Complex.I * b / Pr.T u)
def XiUnitT (Pr : Primes X) (xi0 : X.E) : Prop :=
  ∀ u : Pr.Word, ∃ b : ℤ, ¬ (Pr.T u : ℤ) ∣ b ∧
    ∀ P : {P // P ∈ Pr.vT u}, redP P.1 xi0 = (b : 𝓞 X.E ⧸ P.1.asIdeal)
def CharT.psiC (Ps : CharT X Pr) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (P : {P // P ∈ Pr.vT u}) :
    AddChar (𝓞 X.E ⧸ P.1.asIdeal) ℂ :=
  (σ₀ : X.K →* ℂ).compAddChar (Ps.psiT u P)
end Weil
section Gauss
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
end Gauss
end Formalism.L2.Col


