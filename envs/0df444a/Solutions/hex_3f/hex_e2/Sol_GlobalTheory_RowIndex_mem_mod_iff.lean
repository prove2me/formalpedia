-- Prove2me | solution 1 for GlobalTheory.RowIndex.mem_mod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:41:52.847867+00:00
-- url     : https://prove2.me/submissions/378e3111-c577-44c9-b559-0e0aef9033db

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Theorems.hex_e6.hex_50.Thm_GlobalTheory_RowIndex_glue_mod
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_82.Thm_GlobalTheory_RowLev_SqfCrt_mem_extId_smul_forall_iff
import Theorems.hex_b3.hex_e4.Thm_GlobalTheory_RowLev_exists_prime_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) (hrad : (Ideal.span {(m : 𝓞 I.E)}).IsRadical)
    (T : Submodule (IntAf I.F I.E) I.Lf) (y : I.Lf) :
    (∃ s ∈ T, ∃ z ∈ I.Lf, y.1 = s.1 + (m : I.E ⊗[I.F] Af I.F) • z) ↔
      ∀ u : HeightOneSpectrum (𝓞 I.E), (m : 𝓞 I.E) ∈ u.asIdeal →
        ∃ s ∈ T, y - s ∈ extId I u.asIdeal • (⊤ : Submodule (IntAf I.F I.E) I.Lf) := by
  have crt := GlobalTheory.RowLev.SqfCrt.mem_extId_smul_forall_iff I m hm hrad
  constructor
  · rintro ⟨s, hs, z, hz, e⟩ u hu
    refine ⟨s, hs, (Submodule.mem_smul_top_iff _ _ _).2 ?_⟩
    exact (crt _ (y - s).2).2 ⟨z, hz, by rw [Submodule.coe_sub, e, add_sub_cancel_left]⟩ u hu
  · intro H
    have h0 : Ideal.span {(m : 𝓞 I.E)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast (by omega : m ≠ 0)
    have hfin : {u : HeightOneSpectrum (𝓞 I.E) | (m : 𝓞 I.E) ∈ u.asIdeal}.Finite :=
      (Ideal.finite_factors h0).subset fun u hu => Ideal.dvd_span_singleton.2 hu
    choose! s hs hs' using H
    choose ε h1 h2 h3 h4 using GlobalTheory.RowLev.exists_prime_idempotent I
    obtain ⟨t, hT, key⟩ := glue_mod hfin.toFinset (fun u => extId I u.asIdeal) ε h2 (fun u v h => h3 u v h.symm) T y s
      (fun v hv => hs v (hfin.mem_toFinset.1 hv)) (fun v hv => hs' v (hfin.mem_toFinset.1 hv))
    obtain ⟨z, hz, e⟩ := (crt _ (y - t).2).1
      fun u hu => (Submodule.mem_smul_top_iff _ _ _).1 (key u (hfin.mem_toFinset.2 hu))
    have e' : y.1 - t.1 = (m : I.E ⊗[I.F] Af I.F) • z := e
    exact ⟨t, hT, z, hz, sub_eq_iff_eq_add'.1 e'⟩
end GlobalTheory.RowIndex
