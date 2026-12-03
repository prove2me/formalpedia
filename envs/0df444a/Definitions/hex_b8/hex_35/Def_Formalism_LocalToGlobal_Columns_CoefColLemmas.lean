-- Prove2me | Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- name    : Formalism_LocalToGlobal_Columns_CoefColLemmas
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:34:50.354246+00:00
-- url     : https://prove2.me/theorems/b8358365-624c-50a3-b885-745b7457cb2b
-- title:
--   Coef Col Lemmas
-- statement:
--   Definitions and structural lemmas for Coef Col Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section GLmat
variable {E : Type} [Field E] {n : ℕ}
end GLmat
section DecoAct
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end DecoAct
section KLat
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {ι : Type} [Fintype ι]
end KLat
section Brackets
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K)
end Brackets
section PkEquiv
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
end PkEquiv
section ValsEquiv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
end ValsEquiv
section PkPair
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
end PkPair
section PkPair2
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
end PkPair2
section NonVac
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def extVV (lam : ι → DomWeight n) : Pol K ι n := ten fun τ => extremal K n (lam τ)
theorem extVV_mem (lam : ι → DomWeight n) : extVV K lam ∈ VV K lam :=
  Submodule.subset_span ⟨fun τ => extremal K n (lam τ),
    fun τ => Formalism.GradedWeylDivisibility.hwMem K n n le_rfl _ (natW_antitone (lam τ)), rfl⟩
theorem extVV_ne_zero (lam : ι → DomWeight n) : extVV K lam ≠ 0 := by
  unfold extVV ten
  rw [Finset.prod_ne_zero_iff]
  intro τ _
  have hinj : Function.Injective (Formalism.GradedWeylDivisibility.blockEmb K (k := n) (n := n) τ) :=
    MvPolynomial.rename_injective _ (fun a b h => (Prod.mk.inj h).2)
  exact (map_ne_zero_iff _ hinj).mpr (Formalism.GradedWeylDivisibility.hwNe K n n le_rfl _)
instance VV_nontrivial (lam : ι → DomWeight n) : Nontrivial (VV K lam) :=
  ⟨⟨⟨extVV K lam, extVV_mem K lam⟩, 0, fun h => extVV_ne_zero K lam (congrArg Subtype.val h)⟩⟩
end NonVac
section LastEntry
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
end LastEntry
end Formalism.L2.Col


