-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.simple_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:38:11.923806+00:00
-- url     : https://prove2.me/submissions/1d0db188-7b38-4c6e-ab46-946b63c72e2c

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_7b.hex_e1.Thm_GlobalTheory_CompanionTheory_ContAcr_pow_eq_of_pow_mem
import Theorems.hex_e8.hex_74.Thm_GlobalTheory_CompanionTheory_ContAcr_acr_top
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_4f.hex_23.Thm_GlobalTheory_CompanionTheory_AcrMod_acr_modp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime]
variable {A D : PAlg l} {Γ : Type} [TopologicalSpace Γ]
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (j : A ⟶ D) (e : Γ → (D ⟶ A)) (ind : Clopens Γ → D.A)
    (hmul : ∀ V W, ind (V ⊓ W) = ind V * ind W)
    (hloc : ∀ (h : D.A) z, ∃ V : Clopens Γ, z ∈ V ∧ ind V * (h - Hom.f j (Hom.f (e z) h)) ∈ Ideal.span {D.pi})
    (n : ℕ) (x : D.Acr n) : Simple (mapAcr j n) (fun z => mapAcr (e z) n) (EE ind n) x := by
  have hEmul : ∀ V W, EE ind n (V ⊓ W) = EE ind n V * EE ind n W := fun V W => by
    rw [EE, EE, EE, hmul, map_mul, map_mul]
  have hp := (Fact.out : l.Prime)
  refine acr_top D n (simpleRing _ _ _ hEmul) (fun a z => ⟨⊤, trivial, ?_⟩) (fun g z => ?_) x
  · rw [mapAcr_cris, mapAcr_cris]
  · obtain ⟨π, hπ, -, hπ0, -⟩ := (GlobalTheory.CompanionTheory.AcrMod.acr_modp D n).1
    have hpow := (GlobalTheory.CompanionTheory.AcrMod.acr_modp D n).2.2.2.2.2.1
    have hperf : Function.Surjective fun y : D.A => y ^ l ^ n := (PerfectRing.pow D.A l n).bijective_frobenius.2
    obtain ⟨h, rfl⟩ := hperf g
    obtain ⟨V, hV, hm⟩ := hloc h z
    set c : D.A := Hom.f j (Hom.f (e z) h) with hc
    have hdiff : D.toAcr n (WittVector.teichmuller l (ind V * h)) - D.toAcr n (WittVector.teichmuller l (ind V * c))
        ∈ D.PFil n := by
      rw [← Ideal.Quotient.eq, ← hπ, ← hπ]
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hm
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← hy, map_mul, hπ0, mul_zero]
    have hfin := pow_eq_of_pow_mem hp (D.pow_l_acr n) (hpow _ hdiff).2
    have hidem : EE ind n V ^ l ^ n = EE ind n V := by
      have hi : IsIdempotentElem (EE ind n V) := by
        have := hEmul V V
        rw [inf_idem] at this
        exact this.symm
      exact hi.pow_eq (pow_ne_zero _ hp.ne_zero)
    refine ⟨V, hV, ?_⟩
    have hval : mapAcr j n (mapAcr (e z) n (D.toAcr n (WittVector.teichmuller l (h ^ l ^ n))))
        = D.toAcr n (WittVector.teichmuller l c) ^ l ^ n := by
      rw [mapAcr_toAcr, mapAcr_toAcr, mapW, mapW, WittVector.map_teichmuller, WittVector.map_teichmuller, map_pow,
        map_pow, map_pow, map_pow]
    change _ * _ = _ * mapAcr j n (mapAcr (e z) n _)
    rw [hval]
    simp only [map_mul, mul_pow] at hfin
    rw [map_pow, map_pow]
    change (EE ind n V) ^ l ^ n * _ = (EE ind n V) ^ l ^ n * _ at hfin
    rwa [hidem] at hfin
end GlobalTheory.CompanionTheory.ContAcr
