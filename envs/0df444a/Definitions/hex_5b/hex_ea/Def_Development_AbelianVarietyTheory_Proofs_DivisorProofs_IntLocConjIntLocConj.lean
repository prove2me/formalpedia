-- Prove2me | Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T02:23:10.032517+00:00
-- url     : https://prove2.me/theorems/5bea7ff8-a7ff-446f-a68b-cca56bb59c94
-- title:
--   Int Loc Conj Int Loc Conj
-- statement:
--   Definitions and structural lemmas for Int Loc Conj Int Loc Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntLocConjIntLocConj.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix GlobalTheory.AdelicU
open scoped TensorProduct
namespace GlobalTheory.TamOne
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def intLocIncl (v : HeightOneSpectrum (𝓞 F)) : 𝓞 E →+* intLoc F E v :=
  RingHom.codRestrict (((Algebra.TensorProduct.includeRight : E →ₐ[F] Fv F v ⊗[F] E) : E →+* Fv F v ⊗[F] E).comp
    (algebraMap (𝓞 E) E)) (intLoc F E v) fun x => tmul_mem_intLoc (one_mem _) x
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def stabOne (Λ : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) : Set (GLoc σ J v) :=
  {x | ((matHom _ σ J x : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det = 1 ∧
    x ∈ stabLoc σ J Λ v}
def congRel (Λ : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (𝔞 : Ideal (𝓞 E))
    (x y : stabOne σ J Λ v) : Prop :=
  ∀ z ∈ latLoc F Λ v,
    (((matHom _ σ J x.1 : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) -
      ((matHom _ σ J y.1 : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) *ᵥ z ∈
      latLoc F (𝔞 • Λ) v
end General
def suMat (S : Type) [CommRing S] (c : S →+* S) (r : ℕ) : Set (Matrix (Fin r) (Fin r) S) :=
  {g | (g.map c)ᵀ * g = 1 ∧ g.det = 1}
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (E) in

abbrev cj : E →ₐ[maximalRealSubfield E] E := (IsCMField.complexConj E).toAlgHom
abbrev extIdeal (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) : Ideal (𝓞 E) :=
  v.asIdeal.map (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E))
theorem conj_algebraMap (s : 𝓞 (maximalRealSubfield E)) :
    IsCMField.ringOfIntegersComplexConj E (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s) =
      algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s :=
  (IsCMField.ringOfIntegersComplexConj_eq_self_iff E _).2 ⟨s, rfl⟩
theorem extIdeal_le_comap (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    extIdeal v ≤ (extIdeal v).comap (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) := by
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change IsCMField.ringOfIntegersComplexConj E (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s) ∈ _
  rw [conj_algebraMap]
  exact Ideal.mem_map_of_mem _ hs
def resConj (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) : 𝓞 E ⧸ extIdeal v →+* 𝓞 E ⧸ extIdeal v :=
  Ideal.quotientMap (extIdeal v) (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) (extIdeal_le_comap v)
def intLocConj (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    intLoc (maximalRealSubfield E) E v →+* intLoc (maximalRealSubfield E) E v :=
  (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)).restrict _ _ fun _ hz => sigR_mem_intLoc (cj E) hz
end CM
end GlobalTheory.TamOne


