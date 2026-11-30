-- Prove2me | solution 1 for GlobalTheory.AbLaw.twisted_sections_localise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:04:49.844418+00:00
-- url     : https://prove2.me/submissions/e114eed5-8e7e-4d6d-9cdc-984ebad5c022

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemNonzeroLocusIffMemBasicOpenChart
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsNhdsPowMulTwCoordEqZero
import Definitions.hex_9e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsTwExtendPowMul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_83.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToCharts
import Theorems.hex_74.hex_f0.Thm_P2M_GlobalTheory_AbLaw_eval_Hom_xProd_pow_e6a85275c57a
import Theorems.hex_48.hex_89.Thm_GlobalTheory_AbLaw_exists_pow_mul_twCoord_eq_zero
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_AbLaw_exists_smul_of_twCoord
import Theorems.hex_6d.hex_7a.Thm_GlobalTheory_AbLaw_exists_tw_extend_pow_mul
import Theorems.hex_64.hex_0a.Thm_GlobalTheory_VeryAmpleCharts_compact_quasiSeparated_isAffineOpen
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_exists_prod_sec_nonzeroLocus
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H) (M : LB Y), H.IsLB → M.IsLB → VeryAmpleBy f H s → ∀ (hx : ∀ V : Y.Opens, OperatorsCommute (ι := Fin (m + 1)) (A := fun t => SecOnR f (tw M H t) V) fun i t => SecOnR.mulSec f M t (s i) V) (I : Finset (Fin (m + 1))), (∀ (t : ℤ) (a : SecOnR f (tw M H t) ⊤), SecOnR.restrict f _ (le_top : (⨅ i ∈ I, nonzeroLocus (s i)) ≤ ⊤) a = 0 → ∃ k : ℕ, xProd R I ^ k • GrSum.of (hx ⊤) t a = 0) ∧ ∀ (t : ℤ) (y : SecOnR f (tw M H t) (⨅ i ∈ I, nonzeroLocus (s i))), ∃ (k : ℕ) (t' : ℤ) (a : SecOnR f (tw M H t') ⊤), GrSum.of (hx _) t' (SecOnR.restrict f _ le_top a) = xProd R I ^ k • GrSum.of (hx _) t y := by
  intro R _ Y f H m s M hH hM hv hx I
  obtain ⟨hc, hq, -⟩ := GlobalTheory.VeryAmpleCharts.compact_quasiSeparated_isAffineOpen R Y f H m s hH hv
  obtain ⟨σ, hσ, hV⟩ := GlobalTheory.exists_prod_sec_nonzeroLocus Y H _ s I hH
  refine ⟨fun t a ha => ?_, fun t y => ?_⟩
  · obtain ⟨k, hk⟩ := exists_pow_mul_twCoord_eq_zero Y H M _ σ _ t hH hM hV.symm hc
      ((SecOnR.of f _ ⊤).symm a) ha
    obtain ⟨y', e, hy'⟩ := exists_smul_of_twCoord R Y f H m s M hx ⊤ _ _ t _
      ((SecOnR.of f _ ⊤).symm a) (xProd_pow_mem R I k) rfl
    have h0 : y' = 0 := SecOn.tw_ext fun p l => by
      rw [hy', eval₂Hom_xProd_pow, map_pow]
      have := hk p l
      rw [hσ] at this
      exact this
    refine ⟨k, e.trans ?_⟩
    rw [h0, map_zero, map_zero]
  · obtain ⟨k, a, hk⟩ := exists_tw_extend_pow_mul Y H M _ σ _ t hH hM hV.symm hc hq
      ((SecOnR.of f _ _).symm y)
    obtain ⟨y', e, hy'⟩ := exists_smul_of_twCoord R Y f H m s M hx _ _ _ t _
      ((SecOnR.of f _ _).symm y) (xProd_pow_mem R I k) rfl
    have h0 : SecOn.restrict _ le_top a = y' := SecOn.tw_ext fun p l => by
      rw [hy', eval₂Hom_xProd_pow, map_pow, SecOn.twCoord_restrict]
      have := hk p l
      rw [hσ] at this
      exact this
    refine ⟨k, _, SecOnR.of f _ ⊤ a, Eq.trans ?_ e.symm⟩
    rw [← h0, SecOnR.restrict_of]
end GlobalTheory.AbLaw
