-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.compl_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:49:54.885882+00:00
-- url     : https://prove2.me/submissions/60f5558d-d540-407b-be47-9f36a5009970

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_CompanionTheory_TensOne_hsurj
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution {E S B : Type} [CommRing E] [CommRing S] [CommRing B] {π : E} {g : E →+* S}
    (h : CrystallineSemistableComparison.D.IsCompl π g) (f : E →+* B) (hf : f π = 0) :
    ∃! f' : S →+* B, f'.comp g = f ∧ f' (g π) = 0 := by
  have hle : Ideal.span {π} ≤ (Ideal.span {g π}).comap g := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  let q : E ⧸ Ideal.span {π} →+* S ⧸ Ideal.span {g π} := Ideal.quotientMap _ g hle
  have hqm : ∀ x, q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (g x) := fun x => Ideal.quotientMap_mk
  have hinj : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hqm, Ideal.Quotient.eq_zero_iff_mem] at hx
    have := h.inj 1 x (by simpa using hx)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using this)
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := h.surj 1 y
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [hqm]
    exact (Ideal.Quotient.eq.2 (by simpa using hx)).symm
  let e := RingEquiv.ofBijective q ⟨hinj, hsurj⟩
  have hkill : ∀ a ∈ Ideal.span {π}, f a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hf, mul_zero]
  let f₁ : E ⧸ Ideal.span {π} →+* B := Ideal.Quotient.lift _ f hkill
  have hes : ∀ x, e.symm (Ideal.Quotient.mk _ (g x)) = Ideal.Quotient.mk _ x := fun x => by
    rw [RingEquiv.symm_apply_eq]
    exact (hqm x).symm
  refine ⟨(f₁.comp e.symm.toRingHom).comp (Ideal.Quotient.mk _), ⟨?_, ?_⟩, ?_⟩
  · ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hes]
    exact Ideal.Quotient.lift_mk _ _ _
  · have : Ideal.Quotient.mk (Ideal.span {g π}) (g π) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simp only [RingHom.comp_apply, this, map_zero]
  · rintro f' ⟨h1, h2⟩
    have hfx : ∀ x, ((f₁.comp e.symm.toRingHom).comp (Ideal.Quotient.mk _)) (g x) = f x := fun x => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hes]
      exact Ideal.Quotient.lift_mk _ _ _
    have hz : ((f₁.comp e.symm.toRingHom).comp (Ideal.Quotient.mk (Ideal.span {g π}))) (g π) = 0 := by
      rw [hfx, hf]
    ext y
    obtain ⟨x, hx⟩ := h.surj 1 y
    rw [pow_one] at hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
    have hy : y = g x + c * g π := by rw [hc]; ring
    rw [hy, map_add, map_add, map_mul, map_mul, h2, hz, mul_zero, mul_zero, add_zero, add_zero, hfx]
    exact RingHom.congr_fun h1 x
end GlobalTheory.CompanionTheory.TowerEx
