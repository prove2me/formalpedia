-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.cyc_unimodAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:49.079049+00:00
-- url     : https://prove2.me/submissions/305f1aa9-be17-43ab-8f44-f5b7801ca3a6

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Theorems.hex_13.hex_ee.Thm_Formalism_MainNotions_BridgeRowsGenus_cyc_star_int
import Theorems.hex_ea.hex_dc.Thm_Formalism_MainNotions_BridgeRowsGenus_cyc_natCast_mem_hcompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_20.hex_75.Thm_Formalism_HermitianLatticesTheory_locDual_dualAt_le
import Theorems.hex_2a.hex_62.Thm_Formalism_HermitianLatticesTheory_locDual_dualAt_loc
import Theorems.hex_a3.hex_a6.Thm_Formalism_HermitianLatticesTheory_locDual_loc_dual_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (h : V →ₗ⋆[E] V →ₗ[E] E) (T : ℕ) (L : Submodule (𝓞 E) V) (hL : IsCycT h T L)
    (p : Ideal (𝓞 E)) (hTp : ((T : ℕ) : 𝓞 E) ∉ p) : IsUnimodularAt h p L := by
  obtain ⟨hlat, hint, w₁, _, hgen, hann⟩ := hL
  have hinj : Function.Injective (algebraMap (𝓞 E) E) := IsFractionRing.injective (𝓞 E) E
  unfold IsUnimodularAt
  rw [locDual_dualAt_loc h hinj cyc_star_int p L]
  apply le_antisymm
  · refine le_trans (locDual_dualAt_le h cyc_star_int p L hlat.fg) ?_
    intro x hx
    obtain ⟨s, hs, hsx⟩ := locBasic_mem_locS.mp hx
    obtain ⟨a, ha⟩ := hgen _ hsx
    refine locBasic_mem_locS.mpr ⟨((T : ℕ) : 𝓞 E) * s, (hcompl (K := E) p).mul_mem (cyc_natCast_mem_hcompl p T hTp) hs, ?_⟩
    have h1 : (((T : ℕ) : 𝓞 E) * a) • w₁ ∈ L := (hann _).2 (dvd_mul_right _ _)
    have h2 : ((T : ℕ) : 𝓞 E) • (s • x + a • w₁) ∈ L := L.smul_mem _ ha
    have e : (((T : ℕ) : 𝓞 E) * s) • x =
        ((T : ℕ) : 𝓞 E) • (s • x + a • w₁) - (((T : ℕ) : 𝓞 E) * a) • w₁ := by
      rw [smul_add, mul_smul, mul_smul]
      abel
    rw [e]
    exact L.sub_mem h2 h1
  · refine le_trans ?_ (locDual_loc_dual_le h p L)
    intro x hx
    obtain ⟨s, hs, hsx⟩ := locBasic_mem_locS.mp hx
    exact locBasic_mem_locS.mpr ⟨s, hs, (dualBasic_mem_dual h L _).2 fun y hy => hint y hy _ hsx⟩
end Formalism.MainNotions.BridgeRowsGenus
