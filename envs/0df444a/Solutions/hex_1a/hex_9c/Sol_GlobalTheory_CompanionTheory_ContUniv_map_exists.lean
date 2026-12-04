-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.map_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:45:45.973555+00:00
-- url     : https://prove2.me/submissions/559dc36f-acf9-4579-854f-e84d6a278330

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_CompanionTheory_ContUniv_stage_apply
import Theorems.hex_b2.hex_37.Thm_GlobalTheory_CompanionTheory_ContUniv_stage_cauchy
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_CompanionTheory_ContUniv_stage_ind
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_CompanionTheory_ContFn_complete
import Theorems.hex_2d.hex_e0.Thm_GlobalTheory_CompanionTheory_ContUniv_Tends_unique
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_toCont
import Theorems.hex_f0.hex_e9.Thm_GlobalTheory_CompanionTheory_ContUniv_exists_lim_hom
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_CompanionTheory_ContUniv_tends_const
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (A t : PAlg l) (φ : A ⟶ t) (e : ∀ m : ℕ, ZMod (l ^ m) → t.A)
    (he : ∀ m, CompleteOrthogonalIdempotents (e m))
    (hc : ∀ (m n : ℕ) (h : m ≤ n) (c : ZMod (l ^ m)),
      e m c = ∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e n c') :
    ∃ ψ : A.cont ℤ_[l] ⟶ t, A.toCont ℤ_[l] ≫ ψ = φ ∧ ∀ m c, Hom.f ψ (ind A m c) = e m c := by
  haveI : IsAdicComplete (Ideal.span {t.pi}) t.A := t.compl
  obtain ⟨ψ, hψ⟩ := exists_lim_hom (ϖ := t.pi) (fun m => stage (Hom.f φ) (e m) (he m))
    (stage_cauchy φ e he hc)
  have hconst : ∀ x : A.A, ψ (Hom.f (A.toCont ℤ_[l]) x) = Hom.f φ x := fun x => by
    refine (hψ _).unique ?_
    have : (fun m => stage (Hom.f φ) (e m) (he m) (Hom.f (A.toCont ℤ_[l]) x)) = fun _ => Hom.f φ x := by
      funext m
      rw [stage_apply]
      simp only [ev_toCont]
      rw [← Finset.sum_mul, (he m).complete, one_mul]
    rw [this]
    exact tends_const _
  have hcomm : ψ.comp (A.cont ℤ_[l]).s = t.s := RingHom.ext fun y => by
    have h := hconst (A.s y)
    exact h.trans (RingHom.congr_fun (Hom.comm φ) y)
  refine ⟨⟨ψ, hcomm⟩, Hom.ext (RingHom.ext hconst), fun m c => ?_⟩
  refine (hψ _).unique fun k => ⟨m, fun n hn => ?_⟩
  beta_reduce
  rw [stage_ind φ e he hc hn c, sub_self]
  exact zero_mem _
end GlobalTheory.CompanionTheory.ContUniv
