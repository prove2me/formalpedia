-- Prove2me | solution 1 for GlobalTheory.GenusCong.eps_mem_latS_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:58:52.927379+00:00
-- url     : https://prove2.me/submissions/afe769cf-c923-4e3e-8f5f-ed6b61bfe04b

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Theorems.hex_7d.hex_d1.Thm_GlobalTheory_GenusCong_mem_iff_one_add
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_GenusCong_eps_mulVec
import Theorems.hex_d8.hex_b4.Thm_GlobalTheory_GenusCong_exists_mult
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_61.hex_c5.Thm_Formalism_UG_P_afsplit_eps_idem
import Theorems.hex_4f.hex_ad.Thm_GlobalTheory_NormSum_RepAt_eps_mul_nat
import Theorems.hex_b3.hex_89.Thm_GlobalTheory_NormSum_RepAt_incInt_integral
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_NormSum_RepAt_unit_intAd
import Theorems.hex_ed.hex_1c.Thm_GlobalTheory_NormSum_RepAt_unit_of_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.GenusCong
open GlobalTheory.NormSum.RepAt
namespace GlobalTheory.GenusCong
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (Λ : Submodule (𝓞 E) (Fin n → E)), Module.Finite (𝓞 E) Λ → Submodule.span E (Λ : Set (Fin n → E)) = ⊤ → ∀ (v : HeightOneSpectrum (𝓞 F)), ∃ D : ℕ, 0 < D ∧ ∀ (k X : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), (∀ i j, X i j ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) → afsplitEps E v • (k - 1) = D • X → ∀ u : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F, afsplitEps E v • u ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ ↔ afsplitEps E v • (k *ᵥ u) ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ := by
  intro F E _ _ _ _ _ n Λ hfin hspan v
  obtain ⟨m, hm0, hm⟩ := exists_mult (F := F) Λ hfin hspan
  have hpv := Ideal.absNorm_mem v.asIdeal
  have hp : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  generalize Ideal.absNorm v.asIdeal = p at hpv hp
  refine ⟨p * m, Nat.mul_pos hp hm0, fun k X hX h u => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (E ⊗[F] FiniteAdeleRing (𝓞 F) F), Nat.cast_mul] at h
  rw [eps_mulVec _ _ _ (afsplit_eps_idem v) k X h u, eps_mul_nat]
  let a : intAd F := ⟨afsplitI v p, afsplitI_mem_intAd v _ (natCast_mem _ _)⟩
  exact mem_iff_one_add _ _ _ (natCast_mem _ _) hm (incInt a)
    (unit_of_integral _ incInt_integral a (unit_intAd v p hpv a rfl)) X hX _
end GlobalTheory.GenusCong
