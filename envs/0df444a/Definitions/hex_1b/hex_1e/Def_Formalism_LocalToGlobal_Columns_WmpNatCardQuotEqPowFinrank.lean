-- Prove2me | Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
-- name    : Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:58:09.777378+00:00
-- url     : https://prove2.me/theorems/1b1e2101-44d2-5049-a1ce-4810b3eac5de
-- title:
--   Wmp Nat Card Quot Eq Pow Finrank
-- statement:
--   Definitions and structural lemmas for Wmp Nat Card Quot Eq Pow Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section WmPSym
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
def WmpInt (Q : HeightOneSpectrum (𝓞 E)) (y : E) : Prop :=
  ∃ s : 𝓞 E, s ∉ Q.asIdeal ∧ ∃ r : 𝓞 E, algebraMap (𝓞 E) E s * y = algebraMap (𝓞 E) E r
end WmPSym
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
section WmPUp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
def wmpC (P : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E) (N N₁ : Submodule (𝓞 E) (Sp E n)) : Submodule (𝓞 E) (Sp E n) :=
  Ideal.span {a} • N₁ ⊔ P.asIdeal • N
end WmPUp
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
section WmPK
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def wmpToK (P : HeightOneSpectrum (𝓞 E)) {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [Module (𝓞 E ⧸ P.asIdeal) V]
    [IsScalarTower (𝓞 E) (𝓞 E ⧸ P.asIdeal) V] (p : Submodule (𝓞 E) V) : Submodule (𝓞 E ⧸ P.asIdeal) V where
  carrier := p
  add_mem' := p.add_mem
  zero_mem' := p.zero_mem
  smul_mem' := fun c x hx => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    exact p.smul_mem r hx
variable {P : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [Module (𝓞 E ⧸ P.asIdeal) V]
    [IsScalarTower (𝓞 E) (𝓞 E ⧸ P.asIdeal) V]
end WmPK
section WmPSub
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [Finite V]
end WmPSub
section WmPCountUp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
end WmPCountUp
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
section WmPCountDown
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
end WmPCountDown
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
section WmPMain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))}
end WmPMain
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section LemU
variable {κ K : Type} [CommRing κ] [Field K]
def wmpkTop {r n : ℕ} (h : r ≤ n) (bl : List ℕ) (g : GL (Fin n) κ) (hg : g ∈ blockUT n κ r bl) : GL (Fin r) κ where
  val := restr h g
  inv := restr h (g⁻¹ : GL (Fin n) κ)
  val_inv := by
    rw [← restr_mul h bl _ (Subgroup.inv_mem _ hg), ← Units.val_mul, mul_inv_cancel, Units.val_one, restr_one]
  inv_val := by
    rw [← restr_mul h bl _ hg, ← Units.val_mul, inv_mul_cancel, Units.val_one, restr_one]
end LemU
section Det
variable {κ : Type} [CommRing κ]
end Det
section Red
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ}
  {SG : Finset (HeightOneSpectrum (𝓞 E))}
end Red
section Main
variable {X : Fields} {Pr : Primes X} {R : Formalism.BasicNotions.Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Formalism.L2.DIV.Tup X.F X.E X.K S)
end Main
section Final
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Formalism.BasicNotions.Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Final
end Formalism.L2.Col


