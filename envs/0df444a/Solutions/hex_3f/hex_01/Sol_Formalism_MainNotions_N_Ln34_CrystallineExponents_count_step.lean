-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.count_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:20.566414+00:00
-- url     : https://prove2.me/submissions/b1f751aa-e0b4-4be2-a199-a22b5d3e5436

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_ca.hex_e1.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_sumAt_apply
import Theorems.hex_a5.hex_b2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_mem_Ub
import Theorems.hex_49.hex_a1.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_Ub_anti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
section Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
end Ser
section Cnt
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
private theorem Ub_succ_eq_inf_comap_sumAt {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) (j : ℤ) :
    Ub Fil e (j + 1) =
      Ub Fil e j ⊓ (Fil (-j + 1)).comap (sumAt e j) := by
  ext c
  rw [Submodule.mem_inf, Submodule.mem_comap, mem_Ub, mem_Ub,
    sumAt_apply]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hlt | rfl
    · exact h1 i hlt
    · exact h2
private theorem finrank_comap_subtype_eq_finrank_inf (S N : Submodule LL E) :
    finrank LL ↥(N.comap S.subtype) = finrank LL ↥(S ⊓ N) := by
  rw [← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]
private theorem finrank_map_mkQ_add_finrank_inf (S N : Submodule LL E) [FiniteDimensional LL S] :
    finrank LL ↥(S.map N.mkQ) + finrank LL ↥(S ⊓ N) = finrank LL ↥S := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    finrank_comap_subtype_eq_finrank_inf] at h
  exact h
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
end Cnt
section Quo
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
end Quo
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Fil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
end Fil
end Formalism.MainNotions.N.Ln34.CrystallineExponents
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
include hFa
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (he : ∀ m k, e m k ∈ D ⊓ Fil (-k))
    (hS : ∀ k : ℤ, ∀ w ∈ D ⊓ Fil (-k), ∃ c : Fin r → LL,
      (∀ j < k, ∑ m, c m • e m j ∈ Fil (-j + 1)) ∧ ∑ m, c m • e m k - w ∈ Fil (-k + 1))
    (j : ℤ) :
    finrank LL ↥(Ub Fil e (j + 1)) + finrank LL ↥(D ⊓ Fil (-j)) =
      finrank LL ↥(Ub Fil e j) + finrank LL ↥(D ⊓ Fil (-j + 1)) := by
  have hQfin : FiniteDimensional LL ↥(D ⊓ Fil (-j)) := Submodule.finiteDimensional_of_le inf_le_left
  let Φ : ↥(Ub Fil e j) →ₗ[LL] E ⧸ Fil (-j + 1) :=
    (Fil (-j + 1)).mkQ ∘ₗ sumAt e j ∘ₗ (Ub Fil e j).subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hker : LinearMap.ker Φ =
      (Ub Fil e (j + 1)).comap (Ub Fil e j).subtype := by
    ext ⟨c, hc⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Ub_succ_eq_inf_comap_sumAt, Submodule.mem_inf,
      Submodule.mem_comap]
    change Submodule.Quotient.mk (sumAt e j c) = (0 : E ⧸ Fil (-j + 1)) ↔ c ∈ _ ∧ sumAt e j c ∈ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  have hrange : LinearMap.range Φ = (D ⊓ Fil (-j)).map (Fil (-j + 1)).mkQ := by
    apply le_antisymm
    · rintro y ⟨⟨c, hc⟩, rfl⟩
      refine ⟨sumAt e j c, ?_, rfl⟩
      rw [sumAt_apply]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (he m j)
    · rintro y ⟨w, hw, rfl⟩
      obtain ⟨c, hc1, hc2⟩ := hS j w hw
      refine ⟨⟨c, (mem_Ub Fil e j c).mpr hc1⟩, ?_⟩
      change Submodule.Quotient.mk (sumAt e j c) = (Submodule.Quotient.mk w : E ⧸ Fil (-j + 1))
      rw [Submodule.Quotient.eq, sumAt_apply]
      exact hc2
  have hL1 := finrank_map_mkQ_add_finrank_inf (D ⊓ Fil (-j)) (Fil (-j + 1))
  have hinf : D ⊓ Fil (-j) ⊓ Fil (-j + 1) = D ⊓ Fil (-j + 1) := by
    rw [inf_assoc, inf_eq_right.mpr (hFa (by omega : -j ≤ -j + 1))]
  rw [hinf] at hL1
  rw [hrange, hker, finrank_comap_subtype_eq_finrank_inf,
    inf_eq_right.mpr (Ub_anti Fil e (by omega : j ≤ j + 1))] at hrk
  omega
end Formalism.MainNotions.N.Ln34.CrystallineExponents
