-- Prove2me | Definitions.hex_fd.hex_c4.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:10.160932+00:00
-- url     : https://prove2.me/theorems/fdc42fd6-131a-5451-a54a-8c0a8370815d
-- title:
--   Class Field GSFull
-- statement:
--   Definitions and structural lemmas for Class Field GSFull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean

import Mathlib
import Definitions.hex_b3.hex_49.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGS
import Theorems.hex_83.hex_f5.Thm_GroundTheory_Global_IdeleClassGroup_mk_diagonal
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7f.hex_60.Thm_GroundTheory_ProfCoh_SIdeleClassGroupPos_mk_diagonal
import Theorems.hex_49.hex_24.Thm_GroundTheory_ProfCoh_SIdeleClassGroupPos_mk_eq_one_of_mem
import Theorems.hex_39.hex_59.Thm_GroundTheory_ProfCoh_SIdeleClassGroupPos_toSIdeleClassGroup_surjective
import Theorems.hex_a9.hex_e9.Thm_GroundTheory_ProfCoh_SIdeleClassGroup_mk_diagonal
import Theorems.hex_b9.hex_e9.Thm_GroundTheory_ProfCoh_SIdeleClassGroup_mk_eq_one_of_mem
import Theorems.hex_9e.hex_1c.Thm_GroundTheory_ProfCoh_mem_unitsOutsidePos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField Function
noncomputable section
universe u
section Units
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
theorem sq_mem_unitsOutsidePos {u : IdeleGroup K} (hu : u ∈ unitsOutside S) :
    u ^ 2 ∈ unitsOutsidePos S := by
  refine mem_unitsOutsidePos.2 ⟨pow_mem hu 2, fun w ↦ ?_⟩
  rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
  have h0 : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
      ((infiniteProj w.1 u : (w.1.Completion)ˣ) : w.1.Completion) ≠ 0 :=
    (map_ne_zero _).2 (Units.ne_zero _)
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
theorem mem_unitsOutsidePos_of_isTotallyComplex [IsTotallyComplex K] {u : IdeleGroup K}
    (hu : u ∈ unitsOutside S) : u ∈ unitsOutsidePos S :=
  mem_unitsOutsidePos.2 ⟨hu, fun w ↦
    absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))⟩
end Units
theorem eq_one_of_sq_eq_one_of_odd {G : Type*} [Group G] {n : ℕ} (hn : Odd n) {z : G}
    (h2 : z ^ 2 = 1) (hz : z ^ n = 1) : z = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hz
  exact hz
variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ)
def precompPos :
    (SIdeleClassGroup S →* Multiplicative (ZMod n)) →* (SIdeleClassGroupPos S →* Multiplicative (ZMod n)) where
  toFun f := f.comp (SIdeleClassGroupPos.toSIdeleClassGroup S)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem precompPos_injective : Injective (precompPos S n) := fun _ _ h ↦
  (MonoidHom.cancel_right (SIdeleClassGroupPos.toSIdeleClassGroup_surjective S)).1 h
theorem precompPos_surjective (h : Odd n ∨ IsTotallyComplex K) : Surjective (precompPos S n) := by
  intro ψ
  have hle : sIdeleSubgroup S ≤ (ψ.comp (SIdeleClassGroupPos.mk S)).ker := by
    refine sup_le ?_ fun u hu ↦ ?_
    · rintro _ ⟨a, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, SIdeleClassGroupPos.mk_diagonal, map_one]
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      rcases h with hn | hK
      · refine eq_one_of_sq_eq_one_of_odd hn ?_ (zmod_pow_eq_one _)
        rw [← map_pow, ← map_pow, SIdeleClassGroupPos.mk_eq_one_of_mem S (sq_mem_unitsOutsidePos hu),
          map_one]
      · rw [SIdeleClassGroupPos.mk_eq_one_of_mem S (mem_unitsOutsidePos_of_isTotallyComplex hu),
          map_one]
  exact ⟨QuotientGroup.lift _ _ hle, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ ↦ rfl)⟩
def precompPosEquiv (h : Odd n ∨ IsTotallyComplex K) :
    (SIdeleClassGroup S →* Multiplicative (ZMod n)) ≃* (SIdeleClassGroupPos S →* Multiplicative (ZMod n)) :=
  MulEquiv.ofBijective (precompPos S n) ⟨precompPos_injective S n, precompPos_surjective S n h⟩
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable (Ω) {S n} in

def charEquiv [IsAlgClosure K Ω] (hS : S.Finite) [NeZero n] (h : Odd n ∨ IsTotallyComplex K) :
    ContinuousMonoidHom (galUnramifiedOutside K Ω S) (Multiplicative (ZMod n)) ≃*
      (SIdeleClassGroup S →* Multiplicative (ZMod n)) :=
  (charEquivPos Ω hS).trans (precompPosEquiv S n h).symm
variable {S n}
variable (S n)
end
end GroundTheory.ProfCoh


