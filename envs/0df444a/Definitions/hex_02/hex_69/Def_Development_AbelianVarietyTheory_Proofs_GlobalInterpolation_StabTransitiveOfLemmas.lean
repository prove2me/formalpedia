-- Prove2me | Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:04.382769+00:00
-- url     : https://prove2.me/theorems/026900d0-7501-55c0-893c-91fc63f98f50
-- title:
--   Stab Transitive Of Lemmas
-- statement:
--   Definitions and structural lemmas for Stab Transitive Of Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabTransitiveOfLemmas.lean

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_20.hex_81.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_absFin_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.StabOrbit
open scoped TensorProduct Pointwise Matrix
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke
section Form
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Form
section Length
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
end Length
section Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (v : HeightOneSpectrum (𝓞 F))
theorem mem_OEv_iff (z : Fv F v ⊗[F] E) : z ∈ SelfDualLatticeActions.OEv E v ↔ z ∈ intLoc F E v := by
  constructor
  · intro hz
    refine mem_intLoc_iff_absFin_le_one.2 ((absFin_le_iff F v).2 fun τ => ?_)
    let ψ : v.adicCompletionIntegers F →+* (valBar F v).integer :=
      ((algebraMap (Fv F v) (FvBar F v)).comp (v.adicCompletionIntegers F).subtype).codRestrict _
        fun a => by
          change absBar F v (algebraMap (Fv F v) (FvBar F v) a) ≤ 1
          rw [absBar_algebraMap]
          exact_mod_cast Valued.toNormedField.norm_le_one_iff.2 a.2
    refine (Valuation.integer.integers (valBar F v)).mem_of_integral (x := finEmb F v τ z) ?_
    refine IsIntegral.map_of_comp_eq ψ (finEmb F v τ).toRingHom (RingHom.ext fun a => ?_) hz
    exact ((finEmb F v τ).commutes (a : Fv F v)).symm
  · refine intLoc_induction (p := fun z => z ∈ SelfDualLatticeActions.OEv E v) (fun a ha x => ?_) (zero_mem _)
      (fun _ _ => add_mem) (fun _ => neg_mem)
    have h1 : IsIntegral (v.adicCompletionIntegers F) ((1 : Fv F v) ⊗ₜ[F] (x : E)) :=
      (show IsIntegral ℤ (x : E) from x.2).map_of_comp_eq (algebraMap ℤ _)
        (inclR (F := F) (E := E) (Fv F v)) (RingHom.ext_int _ _)
    have h2 := h1.smul (⟨a, ha⟩ : v.adicCompletionIntegers F)
    convert h2 using 1
    change _ ↔ IsIntegral _ (a • ((1 : Fv F v) ⊗ₜ[F] (x : E)))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
def latMax (L : Submodule (𝓞 E) (Fin M → E)) : Submodule (SelfDualLatticeActions.OEv E v) (SelfDualLatticeActions.Wv E v M) where
  carrier := latLoc F L v
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c _ hy => (latLoc F L v).smul_mem ⟨c.1, (mem_OEv_iff v _).1 c.2⟩ hy
end Local
section Global
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
end Global
end GlobalTheory.StabOrbit


