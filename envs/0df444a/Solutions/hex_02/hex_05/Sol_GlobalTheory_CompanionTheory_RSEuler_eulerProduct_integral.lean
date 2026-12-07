-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.eulerProduct_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:00.767778+00:00
-- url     : https://prove2.me/submissions/834e8a63-912d-4990-ad97-973a9c96b74a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_37.hex_78.Thm_GlobalTheory_CompanionTheory_RSEuler_hasProd_mulExt
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_CompanionTheory_RSEuler_Gf_mul
import Theorems.hex_0c.hex_07.Thm_GlobalTheory_CompanionTheory_RSEuler_Hf_mul
import Theorems.hex_a4.hex_9e.Thm_GlobalTheory_CompanionTheory_RSEuler_hh_zero
import Theorems.hex_6f.hex_dd.Thm_GlobalTheory_CompanionTheory_RSEuler_hh_of_mem
import Theorems.hex_52.hex_70.Thm_GlobalTheory_CompanionTheory_RSEuler_hh_of_notMem
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_CompanionTheory_RSEuler_hh_bound
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_CompanionTheory_RSEuler_indicator_eq
import Theorems.hex_b7.hex_18.Thm_GlobalTheory_CompanionTheory_RSEuler_hasSum_Hf
import Theorems.hex_d9.hex_97.Thm_GlobalTheory_CompanionTheory_RSEuler_integrable_Hf
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7b.hex_84.Thm_GroundTheory_Global_continuous_of_forall_mul_eq
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (adeleAt finUnitAt finUnitsAt intUnitsAtS intUnitsAt
  hasSum_integral_finiteIdeleMeasure_of_invariant integral_finiteIdele_prod_local_mul
  mem_units_iff_ord_eq_zero)
open scoped NumberField.AdeleRing ValuativeRel ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (hB : B0) : E1 := by
  intro S A G σ hσ hA hG'
  have hG : Gd S G σ := hG'
  obtain ⟨hloc, hinj, hsurj, -⟩ := hB
  have hprime : ∀ v, (pOf v).Prime := fun v => (hloc v).2.2.1
  have : Nonempty Pl := ⟨(hsurj 2 Nat.prime_two).choose⟩
  set vOf : ℕ → Pl := Function.invFun pOf with hvOf
  have hv : ∀ v, vOf (pOf v) = v := Function.leftInverse_invFun hinj
  have hsn := (hasSum_Hf hv hprime hinj hsurj hσ hG)
  set L := ∑' m, mulExt (hh vOf S G) m with hL
  have hprod : HasProd (fun v : {v : Pl // v ∉ S} => ∑' n : ℕ, G v.1 (unifUnit (Qv v.1) ^ n)) L := by
    have h1 := hasProd_mulExt (hh vOf S G) σ hσ (hh_zero vOf S G) (hh_bound hv hsurj hG)
    let ι : {v : Pl // v ∉ S} → Nat.Primes := fun v => ⟨pOf v.1, hprime v.1⟩
    have ιinj : Function.Injective ι := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
    have hout : ∀ x, x ∉ Set.range ι → ∑' e, hh vOf S G x e = 1 := fun x hx => by
      obtain ⟨v, hv'⟩ := hsurj x.1 x.2
      have hvS : v ∈ S := by
        by_contra h
        exact hx ⟨⟨v, h⟩, Subtype.ext hv'⟩
      rw [tsum_eq_single 0 fun e he => by rw [← hv']; exact hh_of_mem hv G hvS he, hh_zero]
    have h2 := (ιinj.hasProd_iff hout).2 h1
    exact h2.congr_fun fun v => tsum_congr fun n => (hh_of_notMem hv hG v.2 n).symm
  have hint := integrable_Hf hG hsn.1
  have hinv : ∀ x, ∀ w ∈ finiteIntegralUnits ℚ, Hf S G (x * w) = Hf S G x := fun x w hw =>
    Hf_mul hG x hw
  have hval : ∫ b, Hf S G b ∂finiteIdeleMeasure ℚ = L :=
    (hasSum_integral_finiteIdeleMeasure_of_invariant hint hinv).unique hsn.2
  have hGcont : Continuous (Gf S G) :=
    continuous_of_forall_mul_eq (isOpen_finiteIntegralUnits ℚ) fun x w hw => Gf_mul hG x hw
  have hdep : ∀ b b', (∀ w ∉ S, finUnitAt w b = finUnitAt w b') → Gf S G b = Gf S G b' :=
    fun b b' h => finprod_congr fun v => congrArg (G v.1) (h v.1 v.2)
  have key := integral_finiteIdele_prod_local_mul S A hA hGcont.measurable hdep
    (by rw [indicator_eq]; exact hint)
  refine ⟨hprod.multipliable, ?_⟩
  rw [hprod.tprod_eq, ← hval, ← indicator_eq]
  exact key.2
end GlobalTheory.CompanionTheory.RSEuler
