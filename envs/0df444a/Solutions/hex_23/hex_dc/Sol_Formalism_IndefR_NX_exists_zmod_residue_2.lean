-- Prove2me | solution 2 for Formalism.IndefR.NX.exists_zmod_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:46.898086+00:00
-- url     : https://prove2.me/submissions/bd23c90d-0ed7-4044-aedf-27db64399053

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_e1.hex_da.Thm_Formalism_IndefR_NX_natCast_not_mem_of_coprime_g
import Theorems.hex_e9.hex_09.Thm_Formalism_IndefR_NX_card_residue_of_split
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
namespace Formalism.IndefR.NX
section general
variable {E : Type} [Field E] [NumberField E]
private theorem zmod_eq_of_val_sub_mem_prime (g : ℕ) (hg : g.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal)
    {x y : ZMod g} (h : ((x.val : ℕ) : 𝓞 E) - ((y.val : ℕ) : 𝓞 E) ∈ w.asIdeal) : x = y := by
  haveI := Fact.mk hg
  have hwt : w.asIdeal ≠ ⊤ := w.isPrime.ne_top
  by_contra hne
  have hab : x.val ≠ y.val := fun h' => hne (ZMod.val_injective g h')
  have hxg := ZMod.val_lt x
  have hyg := ZMod.val_lt y
  rcases Nat.lt_or_ge x.val y.val with hlt | hle
  · have hmem : (((y.val - x.val : ℕ)) : 𝓞 E) ∈ w.asIdeal := by
      rw [Nat.cast_sub hlt.le, ← neg_sub]
      exact w.asIdeal.neg_mem h
    have hcop : Nat.Coprime (y.val - x.val) g :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hg).symm
    exact natCast_not_mem_of_coprime_g hwt hw hcop hmem
  · have hmem : (((x.val - y.val : ℕ)) : 𝓞 E) ∈ w.asIdeal := by
      rw [Nat.cast_sub hle]
      exact h
    have hcop : Nat.Coprime (x.val - y.val) g :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hg).symm
    exact natCast_not_mem_of_coprime_g hwt hw hcop hmem
end general
section record
variable (D : D7)
end record
end Formalism.IndefR.NX
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.IndefR.NX
theorem _root_.solution (g : ℕ) (hg : g.Prime) (w : HeightOneSpectrum (𝓞 E))
    (hsplit : ({v : HeightOneSpectrum (𝓞 E) | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal}).ncard = Module.finrank ℚ E)
    (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal) (y : 𝓞 E ⧸ w.asIdeal) :
    ∃ x : ZMod g, Ideal.Quotient.mk w.asIdeal ((x.val : ℕ) : 𝓞 E) = y := by
  haveI := Fact.mk hg
  have hcard := card_residue_of_split g hg w hsplit hw
  haveI : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hg.ne_zero)
  let f : ZMod g → 𝓞 E ⧸ w.asIdeal := fun x => Ideal.Quotient.mk w.asIdeal ((x.val : ℕ) : 𝓞 E)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact zmod_eq_of_val_sub_mem_prime g hg w hw (Ideal.Quotient.eq.1 hxy)
  have hbij := hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨x, hx⟩ := hbij.2 y
  exact ⟨x, hx⟩
end Formalism.IndefR.NX
