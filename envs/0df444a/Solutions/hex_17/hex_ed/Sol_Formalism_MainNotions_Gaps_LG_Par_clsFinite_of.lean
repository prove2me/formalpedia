-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.clsFinite_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:24.143797+00:00
-- url     : https://prove2.me/submissions/4e2d27e3-3291-4d86-a884-995d1ed443fd

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_bd.hex_d2.Thm_Formalism_MainNotions_Gaps_LG_classSet_finite_of_relIndex
import Theorems.hex_61.hex_db.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_princ_le_U
import Theorems.hex_32.hex_bf.Thm_Formalism_UG_P_lattice_class_set_finite_holds
import Theorems.hex_76.hex_7c.Thm_Formalism_UG_P_levelaf_finite_quot
import Theorems.hex_d3.hex_15.Thm_Formalism_UG_P_levelaf_princ_relIndex_ne_zero
import Theorems.hex_98.hex_5e.Thm_Formalism_UG_P_stabilizer_standard_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hσ : ∀ τ : E →+* ℂ, τ.comp (P.σ : E →+* E) = (starRingEnd ℂ).comp τ)
    (hJ : IsHerm (P.σ : E →+* E) P.J) (hdet : IsUnit P.J.det) (hdef : IsTotDef P.σ P.J)
    (hT : P.T ≠ 0) (hgp : ∀ i, P.gp i ≠ 0)
    (hz : ∃ z : 𝓞 E, z * P.pz = (P.T : 𝓞 E))
    (hint : ∀ x ∈ P.Lb, x ∈ dualSet (P.σ : E →+* E) P.J P.Lb)
    (hdual : ∀ y ∈ dualSet (P.σ : E →+* E) P.J P.Lb, (P.T : E) • y ∈ P.Lb) : P.ClsFinite := by
  intro S
  have hD : P.clsD ≠ 0 := mul_ne_zero (mul_ne_zero hT hT) (mul_ne_zero (hgp 0) (hgp 1))
  have hc : ((((P.clsD : ℕ) : 𝒮) : 𝒮) : 𝒜) = levelafC E ((P.clsD : ℕ) : 𝓞 F) := by
    unfold levelafC
    rw [map_natCast, ← Algebra.TensorProduct.natCast_def']
    rfl
  have hfin : Finite (𝒮 ⧸ Ideal.span {((P.clsD : ℕ) : 𝒮)}) :=
    levelaf_finite_quot ((P.clsD : ℕ) : 𝓞 F) (Nat.cast_ne_zero.2 hD) _ hc
  have hne := levelaf_princ_relIndex_ne_zero (n := Fin k) (𝒮) (Ideal.span {((P.clsD : ℕ) : 𝒮)})
  have hstab : stabGL (stdLat (n := Fin k) (A := 𝒜) (𝒮)) = (bc (n := Fin k) (𝒮).subtype).range :=
    stabilizer_standard_lattice _ _ (Fin k) Subtype.val_injective
  have hLU : levelAf P.σ P.J ≤ P.GA := inf_le_left
  have hLS : levelAf P.σ P.J ≤ (bc (n := Fin k) (𝒮).subtype).range := hstab ▸ inf_le_right
  have h1 : (princ (n := Fin k) (𝒮).subtype (Ideal.span {((P.clsD : ℕ) : 𝒮)})).subgroupOf P.GA ≤
      (P.U S).subgroupOf P.GA := by
    intro h hh
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    exact P.cls_princ_le_U hz hint hdual S _ h.2 hh
  have h2 : ((princ (n := Fin k) (𝒮).subtype (Ideal.span {((P.clsD : ℕ) : 𝒮)})).subgroupOf P.GA).relIndex
      ((levelAf P.σ P.J).subgroupOf P.GA) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hLU]
    intro h0
    exact hne (Subgroup.relIndex_eq_zero_of_le_right hLS h0)
  have h3 : ((P.U S).subgroupOf P.GA).relIndex ((levelAf P.σ P.J).subgroupOf P.GA) ≠ 0 := by
    intro h0
    have hd := Subgroup.relIndex_dvd_of_le_left ((levelAf P.σ P.J).subgroupOf P.GA) h1
    rw [h0] at hd
    exact h2 (Nat.eq_zero_of_zero_dvd hd)
  exact classSet_finite_of_relIndex _ _ _ h3
    (lattice_class_set_finite_holds F E (Fin k) P.σ P.J hσ hJ hdet hdef)
end Formalism.MainNotions.Gaps.LG.Par
