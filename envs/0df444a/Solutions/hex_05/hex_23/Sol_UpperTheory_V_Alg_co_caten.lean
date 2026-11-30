-- Prove2me | solution 1 for UpperTheory.V.Alg.co_caten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:36.468356+00:00
-- url     : https://prove2.me/submissions/ef6a5126-a6a4-4355-8cc7-c607a8a31cc8

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_08.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RegularLocalRegularSequence_ExistsIsRegularOfListEqMaximalIdeal
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_32.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoCaten
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b5.hex_76.Thm_GlobalTheory_FormalIsogeny_isRegularLocalRing_mvPowerSeries
import Theorems.hex_1e.hex_e7.Thm_GlobalTheory_FormalIsogeny_mem_maximalIdeal_iff_constantCoeff
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_79.hex_97.Thm_PI_UnitaryGroupMassFormula_RLRS_IsRegularLocalRing_exists_isRegular_ofList_eq_maximalIdeal
import Theorems.hex_cd.hex_dc.Thm_ReciprocityTheory_CA_IsCM_height_add_ringKrullDim_quotient
import Theorems.hex_98.hex_23.Thm_ReciprocityTheory_CA_IsCM_height_eq_height_add_height_map_quotient
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_5f.hex_60.Thm_UpperTheory_V_Alg_co_ev
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_0e.hex_f8.Thm_UpperTheory_V_Alg_co_surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
private theorem cm_of_regular (A : Type) [CommRing A] [IsRegularLocalRing A] : ReciprocityTheory.CA.IsCM A := by
  obtain ⟨xs, h1, h2, h3⟩ :=
    PI.UnitaryGroupMassFormula.RLRS.IsRegularLocalRing.exists_isRegular_ofList_eq_maximalIdeal A
  exact ⟨inferInstance, xs.length, h2.symm, xs, rfl, fun r hr => h1 ▸ Ideal.subset_span hr, h3⟩
private theorem dim_quot (A : Type) [CommRing A] [IsRegularLocalRing A] (P : Ideal A) [P.IsPrime]
    (p : Ideal (A ⧸ P)) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim ((A ⧸ P) ⧸ p) = ringKrullDim (A ⧸ P) := by
  have h := cm_of_regular A
  set Q := p.comap (Ideal.Quotient.mk P) with hQ
  have hPQ : P ≤ Q := fun x hx => by
    rw [hQ, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact p.zero_mem
  have hp : Q.map (Ideal.Quotient.mk P) = p :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective p
  have e1 := h.height_add_ringKrullDim_quotient P
  have e2 := h.height_add_ringKrullDim_quotient Q
  have e3 := h.height_eq_height_add_height_map_quotient P Q hPQ
  have e4 : ringKrullDim ((A ⧸ P) ⧸ p) = ringKrullDim (A ⧸ Q) := by
    rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ), hp]
  rw [hp] at e3
  rw [e4]
  rw [e3, ← e1, WithBot.coe_add, add_assoc] at e2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
  rw [← hn] at e2
  exact ENat.WithBot.natCast_add_cancel.1 e2
end

set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.Alg
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] [IsDomain R] (p : Ideal R) [p.IsPrime], (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) = ringKrullDim R := by
  intro O _ _ _ _ R _ _ hR _ p _
  have hn : IsNoetherianRing R := hR.toIsNoetherian
  obtain ⟨s, hs⟩ : (maximalIdeal R).FG := IsNoetherian.noetherian _
  haveI := co_mvps O O s
  obtain ⟨F, ⟨-, hF⟩, -⟩ := co_ev O O R s (Algebra.ofId O R) (fun i => i.1)
    (fun i => hs ▸ Ideal.subset_span i.2)
  have hsurj : Function.Surjective F := by
    refine co_surj O _ R F (le_sup_of_le_left ?_)
    rw [← hs, Ideal.span_le]
    intro y hy
    have := hF ⟨y, hy⟩
    simp only at this
    rw [← this]
    exact Ideal.mem_map_of_mem _ (GlobalTheory.FormalIsogeny.mem_maximalIdeal_iff_constantCoeff.2 (by simp))
  haveI : IsRegularLocalRing (MvPowerSeries s O) :=
    GlobalTheory.FormalIsogeny.isRegularLocalRing_mvPowerSeries O s
  haveI : (RingHom.ker F).IsPrime := RingHom.ker_isPrime _
  let e : (MvPowerSeries s O ⧸ RingHom.ker F) ≃+* R := RingHom.quotientKerEquivOfSurjective hsurj
  have h := dim_quot (MvPowerSeries s O) (RingHom.ker F) (p.comap e)
  rw [RingEquiv.height_comap, ringKrullDim_eq_of_ringEquiv e,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (p.comap e) p e
      (Ideal.map_comap_of_surjective _ e.surjective p).symm)] at h
  exact h
end UpperTheory.V.Alg
