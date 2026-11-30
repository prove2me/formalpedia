-- Prove2me | solution 1 for PositivityTheory.HtPt.Gc.chart_ii
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:27:50.009259+00:00
-- url     : https://prove2.me/submissions/67af284a-786c-4e04-93a9-5e3b0a2b966b

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
import Definitions.hex_de.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcDescend
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcBase
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Theorems.hex_b3.hex_71.Thm_P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b
import Theorems.hex_a0.hex_5c.Thm_PositivityTheory_HtPt_Gc_pow_smul_mem
import Theorems.hex_c9.hex_03.Thm_PositivityTheory_HtPt_Gc_ht_mem_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_59.hex_00.Thm_PositivityTheory_HtPt_Gc_bc_iso
import Theorems.hex_44.hex_93.Thm_PositivityTheory_HtPt_Gc_test_descend
import Theorems.hex_f7.hex_13.Thm_PositivityTheory_HtPt_Gc_test_incl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc
namespace PositivityTheory.HtPt.Gc
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A), κ ∣ (p : A) ^ R → Module.Projective A D.om' → D.HasTestPoints κ → D.om' ≤ D.om ∧ (∀ x ∈ D.om, κ • x ∈ D.om') := by
  intro A K _ _ _ _ _ _ _ _ E _ _ c hc p R N hp Ω _ _ _ _ D κ hκ hP hT
  refine ⟨om'_le D, fun x hx => ?_⟩
  have hp0 : algebraMap A K ((p : A) ^ R) ≠ 0 := by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hlat : D.om'.IsLattice K := by
    haveI : Module.Finite A D.om := haveI := D.om_lat; Submodule.IsLattice.finite K D.om
    refine ⟨Submodule.FG.of_le D.om_lat.fg (om'_le D), ?_⟩
    rw [eq_top_iff, ← D.om_lat.span_eq_top, Submodule.span_le]
    intro y hy
    have : y = (algebraMap A K ((p : A) ^ R))⁻¹ • (((p : A) ^ R) • y) := by
      rw [← algebraMap_smul K ((p : A) ^ R) y, smul_smul, inv_mul_cancel₀ hp0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (pow_smul_mem D hy))
  refine test_incl A K Ω D.om' _ hlat hP fun q hq h1 => ?_
  by_cases hpq : (p : A) ∈ q
  swap
  · refine ⟨(p : A) ^ R, fun h => hpq (hq.mem_of_pow_mem R h), ?_⟩
    exact pow_smul_mem D (D.om.smul_mem κ hx)
  obtain ⟨C, O, _, _, _, _, _, v, φ, V, Ω', _, _, _, _, _, _, _, _, P, ι, hv, hφ, hcen, hred⟩ :=
    hT q hq h1 hpq
  letI : Algebra A O := φ.toAlgebra
  obtain ⟨j, hj, -, hj1⟩ := bc_iso A K Ω D.om C v O hv Ω' P.om ι D.om_lat D.om_proj P.om_lat
    hred.span_eq hred.rank_eq
  obtain ⟨s, hs, hsx⟩ := test_descend A K C v O hv q D.om (D.om'.comap D.om.subtype)
    (κ • ⟨x, hx⟩) hq h1 hφ hcen (by
      obtain ⟨t, ht, hte⟩ := P.κ_mem (ι ⟨x, hx⟩)
        (hred.span_eq ▸ Submodule.subset_span ⟨_, rfl⟩)
      have h2 := ht_mem_span D φ P ι hred ht
      rw [hte, ← ι.map_smulₛₗ, ← hj1] at h2
      have h3 : Submodule.span O (ι '' {x : D.om | (x : Ω) ∈ D.om'}) =
          (Submodule.span O ((fun y : D.om => (1 : O) ⊗ₜ[A] y) ''
            (D.om'.comap D.om.subtype : Set D.om))).map j := by
        rw [Submodule.map_span, Set.image_image]
        simp only [hj1]
        rfl
      rw [h3] at h2
      obtain ⟨z, hz, hze⟩ := h2
      rwa [← hj hze])
  exact ⟨s, hs, hsx⟩
end PositivityTheory.HtPt.Gc
