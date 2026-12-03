-- Prove2me | solution 1 for Formalism.BasicNotions.gIdx_of_cand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:27:46.827831+00:00
-- url     : https://prove2.me/submissions/f8391bf9-0d87-4425-a6b7-122953f750c4

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_d0.hex_a2.Thm_Formalism_BasicNotions_hNeZero_of_hP_ne_zero
import Theorems.hex_77.hex_b7.Thm_Formalism_BasicNotions_primeClass_eq_inert_iff
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_78.Thm_Formalism_HC_Frame_addOrderOf_h_dvd
import Theorems.hex_8b.hex_50.Thm_Formalism_HC_Frame_addOrderOf_h_dvd_two_pow
import Theorems.hex_17.hex_f9.Thm_Formalism_HC_Frame_o_nsmul_of_h_eq_zero
import Theorems.hex_9f.hex_b7.Thm_Formalism_HC_Frame_o_pos
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module NumberField
noncomputable section
namespace Formalism.BasicNotions
namespace D7
variable (D : D7)
end D7
namespace D7
variable (D : D7)
end D7
namespace FBC
open TensorProduct IsLocalRing
section Tower
variable {A K O Kf V W ι : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing O] [Algebra A O] [Field Kf] [Algebra O Kf] [Algebra K Kf]
    [Algebra A Kf] [IsScalarTower A O Kf] [IsScalarTower A K Kf]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] [Module K W] [IsScalarTower K Kf W]
    [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]
end Tower
section Ext
open IsDedekindDomain
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext
section Ext2
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext2
section Ext3
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext3
section Ext4
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext4
section Fin
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Fin
section Same
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Same
end FBC
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace D7
end D7
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7}
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace D7
variable (D : D7)
end D7
private theorem hEv_of_large_order {D : D7} (L : SizeData₂ D) (p : ℕ)
    (hx : L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf (Formalism.MainNotions.G.hP D p) : ℝ)) : Formalism.MainNotions.G.HEv D p := by
  by_contra hne
  have ho : Odd (addOrderOf (Formalism.MainNotions.G.hP D p)) := Nat.not_even_iff_odd.1 hne
  have hcop : Nat.Coprime (addOrderOf (Formalism.MainNotions.G.hP D p)) (2 ^ D.R.toFrame.e) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ho)
  have h0 : D.R.toFrame.h (Formalism.MainNotions.G.hP D p) = 0 := AddMonoid.addOrderOf_eq_one_iff.1
    (Nat.eq_one_of_dvd_coprimes hcop (D.R.toFrame.addOrderOf_h_dvd _) (D.R.toFrame.addOrderOf_h_dvd_two_pow _))
  have hle : addOrderOf (Formalism.MainNotions.G.hP D p) ≤ D.R.toFrame.o := Nat.le_of_dvd D.R.toFrame.o_pos
    (addOrderOf_dvd_iff_nsmul_eq_zero.2 (D.R.toFrame.o_nsmul_of_h_eq_zero h0))
  have hle' : (addOrderOf (Formalism.MainNotions.G.hP D p) : ℝ) ≤ (D.R.o : ℝ) := by exact_mod_cast hle
  have hlt : L.sc.x ^ (L.sc.eps / 100) < L.sc.x ^ (L.sc.eps / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt L.sc.one_lt_alt (by linarith [L.sc.eps_pos])
  linarith [L.o_tie]
namespace D7
open IsDedekindDomain
variable (D : D7)
end D7
end Formalism.BasicNotions
end
end

set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (K : Formalism.MainNotions.G.Consts)
    (h3 : 3 ≤ L.sc.x ^ (L.sc.ez / 5)) (u : D.what₂.Word) (p : ℕ) (hc : Formalism.MainNotions.G.Cand D L K p)
    (hpT : p ≠ (D.mem u).A.T) : GIdx D.host (D.mem u).A.T p := by
  obtain ⟨hp, _, hc0, hord, _⟩ := hc
  have hc0' : primeClass D.host.toHostRaw p = PrimeClass.inertClass := hc0
  obtain ⟨hs, -, -, hjne, -⟩ := (primeClass_eq_inert_iff D.host.toHostRaw).1 hc0'
  have hne2 : p ≠ 2 := by rintro rfl; exact hs D.host.two_mem_small
  refine ⟨hp, ?_, hc0, hNeZero_of_hP_ne_zero D p hp hc0 (hEv_of_large_order L p hord), fun h => ?_, ?_⟩
  · by_contra h
    have hp3 : p = 3 := by
      have h5 : p < 5 := not_le.1 h
      have h2 := hp.two_le
      interval_cases p
      · exact absurd rfl hne2
      · rfl
      · exact absurd hp (by norm_num)
    have hp4 : p ≤ D.host.splitBound := by
      rw [hp3]
      exact le_trans (Nat.le_floor (by exact_mod_cast h3)) L.split_tie
    exact hjne (D.host.split_small p hp hne2 hp4)
  · have := P.level_split p h
    rw [show D.host.cls p = PrimeClass.inertClass from hc0] at this
    cases this
  · exact fun h => hpT ((Nat.prime_dvd_prime_iff_eq hp (D.mem u).A.T_prime).1 h)
end Formalism.BasicNotions
