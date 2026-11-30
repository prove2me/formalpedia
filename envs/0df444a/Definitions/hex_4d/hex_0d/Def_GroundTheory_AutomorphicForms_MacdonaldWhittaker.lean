-- Prove2me | Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
-- name    : GroundTheory_AutomorphicForms_MacdonaldWhittaker
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:35:04.447087+00:00
-- url     : https://prove2.me/theorems/4d0d54de-ac4e-5019-a12d-7e17ca19711d
-- title:
--   Macdonald Whittaker
-- statement:
--   Definitions and structural lemmas for Macdonald Whittaker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_dd.hex_2f.Thm_GroundTheory_Automorphic_Iwasawa_exists_eq_mul_torusPow_iwasawaExponent
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_bf.hex_d1.Thm_GroundTheory_Automorphic_Spherical_bdd_one_of_mem_maximalIdeal
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_b3.hex_72.Thm_GroundTheory_Automorphic_Spherical_mem_of_bdd
import Theorems.hex_1e.hex_48.Thm_GroundTheory_Automorphic_Spherical_residue_residueLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
noncomputable local instance fintypeResidue'' : Fintype 𝓀[F] := Fintype.ofFinite _
theorem inv_mul_mem_of_mem_maximalIdeal {y : 𝒪[F]} (hy : y ∈ IsLocalRing.maximalIdeal 𝒪[F]) :
    π⁻¹ * (y : F) ∈ 𝒪[F] := by
  refine mem_of_bdd ?_
  have h := (bdd_zpow (F := F) (-1)).mul (bdd_one_of_mem_maximalIdeal hy)
  rwa [_root_.zpow_neg_one, neg_add_cancel] at h
def residueChar (ψ₀ : AddChar F ℂ) (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) : AddChar 𝓀[F] ℂ where
  toFun x := ψ₀ (π⁻¹ * (residueLift F x : F))
  map_zero_eq_one' := by
    refine hψ₀ _ (inv_mul_mem_of_mem_maximalIdeal ?_)
    rw [← IsLocalRing.residue_eq_zero_iff, residue_residueLift]
  map_add_eq_mul' x y := by
    have hm : residueLift F (x + y) - (residueLift F x + residueLift F y) ∈
        IsLocalRing.maximalIdeal 𝒪[F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_add, residue_residueLift,
        residue_residueLift, residue_residueLift, sub_self]
    have h1 := hψ₀ _ (inv_mul_mem_of_mem_maximalIdeal hm)
    rw [← AddChar.map_add_eq_mul, ← mul_add]
    have : π⁻¹ * ((residueLift F (x + y) : 𝒪[F]) : F) =
        π⁻¹ * (((residueLift F x + residueLift F y : 𝒪[F])) : F) +
          π⁻¹ * ((residueLift F (x + y) - (residueLift F x + residueLift F y) : 𝒪[F]) : F) := by
      push_cast
      ring
    rw [this, AddChar.map_add_eq_mul, h1, mul_one]
    push_cast
    rfl
theorem exists_iwasawa_decomp (g : GL (Fin n) F) :
    ∃ p : GL (Fin n) F × GL (Fin n) F, p.1 ∈ unipotent F n ∧ p.2 ∈ integralGL F n ∧
      g = p.1 * torusPow F n (iwasawaExponent F n g) * p.2 := by
  obtain ⟨u, hu, k, hk, h⟩ := exists_eq_mul_torusPow_iwasawaExponent F n g
  exact ⟨(u, k), hu, hk, h⟩
def iwasawaUnip (g : GL (Fin n) F) : GL (Fin n) F := (exists_iwasawa_decomp g).choose.1
def iwasawaInt (g : GL (Fin n) F) : GL (Fin n) F := (exists_iwasawa_decomp g).choose.2
variable (ψ₀ : AddChar F ℂ) (z : Fin n → ℂˣ) in

def sphericalWhittaker (g : GL (Fin n) F) : ℂ :=
  if Antitone (iwasawaExponent F n g) then
    Whittaker.psiN ψ₀ (iwasawaUnip g) * halfModulus F (iwasawaExponent F n g) *
      evalAt z (schur (iwasawaExponent F n g))
  else 0
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Spherical
end GroundTheory.Automorphic


