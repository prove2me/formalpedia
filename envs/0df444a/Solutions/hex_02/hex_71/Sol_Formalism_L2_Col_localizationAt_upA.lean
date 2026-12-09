-- Prove2me | solution 1 for Formalism.L2.Col.localizationAt_upA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:43.938238+00:00
-- url     : https://prove2.me/submissions/27205ef0-26f9-48a4-90c2-aa16e5fdd290

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Col_localizationAt_mono
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_localization_le_of_le_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {q : 𝓞 E} (hq : q ∈ P.asIdeal) (hq2 : q ∉ P.asIdeal ^ 2)
    {N M : Submodule (𝓞 E) (Sp E n)} (hNM : N ≤ M) (hMN : M ≤ localization₂ P.asIdeal N) {x z : Sp E n} (hz : z ∈ M) {u : 𝓞 E}
    (hu : u ∉ P.asIdeal) (hx : x - u • z ∈ P.asIdeal • N) :
    localization₂ P.asIdeal (upA P.asIdeal N x) =
      localization₂ P.asIdeal (M ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • z}) := by
  have hq0 : algebraMap (𝓞 E) E q ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact hq2 (Ideal.zero_mem _)
  apply le_antisymm
  · refine localization_le_of_le_localization P (sup_le ((hNM.trans le_sup_left).trans (le_locP _ _)) ?_)
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨r', hr'⟩ := neighbourConstruct_mem_inv.1 hb q hq
    have e1 : b • x = b • (x - u • z) + (r' * u) • ((algebraMap (𝓞 E) E q)⁻¹ • z) := by
      have e2 : (r' * u) • ((algebraMap (𝓞 E) E q)⁻¹ • z) = b • (u • z) := by
        rw [← algebraMap_smul E (r' * u), smul_smul, map_mul, hr', ← algebraMap_smul E u z, smul_smul]
        congr 1
        field_simp
      rw [e2, ← smul_add, sub_add_cancel]
    rw [e1]
    refine le_locP _ _ (Submodule.add_mem _ (Submodule.mem_sup_left (hNM (inv_smul_mem hb hx))) ?_)
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · have hNA : N ≤ upA P.asIdeal N x := le_sup_left
    refine localization_le_of_le_localization P (sup_le (hMN.trans (localizationAt_mono P hNA)) ?_)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨a', ha', r0, hr0, har⟩ := exists_inv_unif P hq hq2
    refine (mem_locP P _ _).2 ⟨r0 * u, fun hm => (P.isPrime.mem_or_mem hm).elim hr0 hu, ?_⟩
    have e1 : (r0 * u) • ((algebraMap (𝓞 E) E q)⁻¹ • z) = a' • x - a' • (x - u • z) := by
      rw [← smul_sub, sub_sub_cancel, ← algebraMap_smul E (r0 * u), smul_smul, map_mul, ← har, ← algebraMap_smul E u z,
        smul_smul]
      congr 1
      field_simp
    rw [e1]
    refine Submodule.sub_mem _ ((le_sup_right : _ ≤ upA P.asIdeal N x) (Submodule.subset_span ⟨a', ha', rfl⟩)) ?_
    exact hNA (inv_smul_mem ha' hx)
end Formalism.L2.Col
