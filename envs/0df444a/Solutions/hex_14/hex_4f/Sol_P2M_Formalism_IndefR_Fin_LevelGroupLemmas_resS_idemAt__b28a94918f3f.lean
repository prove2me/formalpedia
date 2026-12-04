-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:30.014759+00:00
-- url     : https://prove2.me/submissions/10537412-e06c-4d0e-90eb-8b5a93f6d771

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_b8.hex_c6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_comm_mem_intAE
import Theorems.hex_e3.hex_da.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_exists_principal_pow
import Theorems.hex_b2.hex_ac.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_comm_comm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_83.Thm_Formalism_IndefR_Fin_finPart_incA
import Theorems.hex_79.hex_14.Thm_Formalism_L2_DIV_resS_eq_zero_iff
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e : AE D} {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt e PP)
    (e' : Formalism.L2.Herm.intAf D.host.F D.host.E) (he' : (e' : Lev.EAf D) = toEAf D e) :
    Formalism.L2.DIV.resS D.host.F PP e' = 1 := by
  classical
  have hidem : e' * e' = e' := Subtype.ext (by
    show (e' : Lev.EAf D) * e' = e'
    rw [he', ← map_mul, hPP.1.1])
  haveI : PP.asIdeal.IsPrime := PP.isPrime
  have hI : IsIdempotentElem (Formalism.L2.DIV.resS D.host.F PP e') := by
    show _ * _ = _
    rw [← map_mul, hidem]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hI with h0 | h1
  · exfalso
    obtain ⟨π, hπPP, hπ0, m, hπ⟩ := exists_principal_pow PP
    have hmem : e' ∈ Formalism.L2.DIV.idS D.host.F PP.asIdeal := (Formalism.L2.DIV.resS_eq_zero_iff PP e').1 h0
    have hpow : e' ∈ Ideal.span {Formalism.L2.DIV.oToS D.host.F D.host.E π} := by
      have h2 : e' ^ (m + 1) ∈ (Formalism.L2.DIV.idS D.host.F PP.asIdeal) ^ (m + 1) := Ideal.pow_mem_pow hmem (m + 1)
      have h3 : e' ^ (m + 1) = e' := IsIdempotentElem.pow_succ_eq m hidem
      rw [h3] at h2
      unfold Formalism.L2.DIV.idS at h2
      rwa [← Ideal.map_pow, hπ, Ideal.map_span, Set.image_singleton] at h2
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hpow
    apply (hPP.2 π hπ0).1 hπPP
    have hsv : (s : D.host.E ⊗[D.host.F] Af D.host.F) * ((π : D.host.E) ⊗ₜ[D.host.F] (1 : Af D.host.F)) =
        toEAf D e := by
      have := congrArg (fun x : Formalism.L2.Herm.intAf D.host.F D.host.E => (x : D.host.E ⊗[D.host.F] Af D.host.F)) hs
      rw [← he']
      exact this
    have hπE : (π : D.host.E) ≠ 0 := by
      intro h; apply hπ0; exact FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E (by rw [map_zero]; exact h)
    have hfe : finPart D e = (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) (toEAf D e) :=
      (comm_comm _).symm
    have key : finPart D (e * incA D ((π : D.host.E)⁻¹)) =
        (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) (s : D.host.E ⊗[D.host.F] Af D.host.F) := by
      calc finPart D (e * incA D ((π : D.host.E)⁻¹))
          = finPart D e * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (π : D.host.E)⁻¹) := by rw [map_mul, finPart_incA]
        _ = (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F))
              ((s : D.host.E ⊗[D.host.F] Af D.host.F) * ((π : D.host.E) ⊗ₜ[D.host.F] (1 : Af D.host.F))) *
            ((1 : Af D.host.F) ⊗ₜ[D.host.F] (π : D.host.E)⁻¹) := by rw [hfe, hsv]
        _ = (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) (s : D.host.E ⊗[D.host.F] Af D.host.F) *
            (((1 : Af D.host.F) ⊗ₜ[D.host.F] (π : D.host.E)) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (π : D.host.E)⁻¹)) := by
            rw [map_mul, Algebra.TensorProduct.comm_tmul, mul_assoc]
        _ = _ := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_inv_cancel₀ hπE, ← Algebra.TensorProduct.one_def,
              mul_one]
    rw [key]
    exact comm_mem_intAE s.2
  · exact h1
end Formalism.IndefR.Fin.LevelGroupLemmas
