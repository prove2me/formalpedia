-- Prove2me | solution 1 for GlobalTheory.AdaptUnitary.exists_coprime_nsmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:19:23.284552+00:00
-- url     : https://prove2.me/submissions/049a8a3b-432f-4be2-a5cd-966ea455e694

import Mathlib
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_GenusSelfDual_exists_nsmul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdaptUnitary
open NumberField IsDedekindDomain
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.GenusSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.AdaptUnitary
theorem _root_.solution (m : ℕ) (L : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E)
    (h : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (m : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal →
      ∃ s ∉ v.asIdeal, algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s • x ∈ L) :
    ∃ k : ℕ, k.Coprime m ∧ k • x ∈ L := by
  let J : Ideal ℤ := (L.toAddSubgroup.toIntSubmodule).comap (LinearMap.toSpanSingleton ℤ _ x)
  have hJ : ∀ k : ℤ, k ∈ J ↔ k • x ∈ L := fun k => Iff.rfl
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hg' : ∀ k : ℤ, k • x ∈ L ↔ g ∣ k := fun k => by
    rw [← hJ, hg]; exact Ideal.mem_span_singleton
  refine ⟨g.natAbs, Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpm hpg => ?_), ?_⟩
  · obtain ⟨k, hk, hkx⟩ := exists_nsmul_mem hp L x fun v hv => h v (by
      obtain ⟨c, rfl⟩ := hpm
      rw [Nat.cast_mul]
      exact v.asIdeal.mul_mem_right _ hv)
    rw [← natCast_zsmul, hg', ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hkx
    exact hk (hpg.trans hkx)
  · rw [← natCast_zsmul, hg']
    exact Int.dvd_natAbs.2 dvd_rfl
end GlobalTheory.AdaptUnitary
