-- Prove2me | solution 1 for GlobalTheory.Cyc.act_mem_FonD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:56:01.835786+00:00
-- url     : https://prove2.me/submissions/278fc28f-b765-43f5-8a11-255993350c08

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_Cyc_mem_FonD
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_Cyc_act_mem_EurT
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
namespace GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
section Rings₀
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
namespace Series
end Series
namespace Completion
open Series
variable (n : ℕ)
variable {l O n}
variable (l O n)
end Completion
end Rings₀
open Series Completion
variable {l}
section Rings
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}
variable (io)
end Rings
section Module
private theorem map_map_gen {Z O W M : Type} [CommRing Z] [CommRing O] [CommRing W] [Algebra Z O]
    [Algebra Z W] [AddCommGroup M] [Module O M] {a b c d : W →ₐ[Z] W} {f g h k : M →ₗ[O] M}
    (h1 : ∀ w, a (b w) = c (d w)) (h2 : ∀ t, f (g t) = h (k t)) (y : (O ⊗[Z] W) ⊗[O] M) :
    TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) a).toLinearMap f
      (TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) b).toLinearMap g y) =
    TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) c).toLinearMap h
      (TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) d).toLinearMap k y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r t =>
    simp only [TensorProduct.map_tmul, h2]
    congr 1
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul o w => simp [h1]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {LL : FinExt l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)}
end Module
section Fon
variable {P : LocPrime l} {AI : LocAinf l P} {K LL : FinExt l}
  {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)}
private theorem act_act_TW {g h h' : ↥(GK K)} (e : h * g = g * h') (z : TW (RW LL) T) :
    TWact (AI.gRW LL (h : GQ l)) T h (TWact (AI.gRW LL (g : GQ l)) T g z) =
      TWact (AI.gRW LL (g : GQ l)) T g (TWact (AI.gRW LL (h' : GQ l)) T h' z) := by
  have h1 : ∀ w, (AI.actWCbHom (h : GQ l)).toAlgHom ((AI.actWCbHom (g : GQ l)).toAlgHom w) =
      (AI.actWCbHom (g : GQ l)).toAlgHom ((AI.actWCbHom (h' : GQ l)).toAlgHom w) := fun w => by
    have e' : (h : GQ l) * g = (g : GQ l) * h' := congrArg Subtype.val e
    have := congrArg AI.actWCbHom e'
    rw [map_mul, map_mul] at this
    exact congrArg (fun u : WCb l ≃ₐ[ℤ_[l]] WCb l => u w) this
  have h2 : ∀ t, T.actT h (T.actT g t) = T.actT g (T.actT h' t) := fun t => by
    have := congrArg T.ρ e
    rw [map_mul, map_mul] at this
    exact Subtype.ext (congrArg (fun u : Module.End ↥LL.1 T.V => u t) this)
  exact map_map_gen h1 h2 z
end Fon
example : phi 2 ℤ_[2] PowerSeries.X = PowerSeries.X ^ 2 + 2 * PowerSeries.X := by rw [phi_X]; ring
example : QQ 2 ℤ_[2] 2 = PowerSeries.X ^ 2 + 2 * PowerSeries.X + 2 := by
  simp [QQ, XX, Finset.sum_range_succ]; ring
example (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l) (a : Cb l) (ha : a ^ l ^ 2 = a) :
    (l : WCb l) * WittVector.teichmuller l a ∈ Eur io :=
  (Eur io).mul_mem (natCast_mem _ l) (teichmuller_mem_Eur io two_pos ha)
example (O : Type) [CommRing O] [Algebra ℤ_[l] O] (n : ℕ) :
    phiEE l O n (toEE l O n letπ) = (1 + toEE l O n letπ) ^ l - 1 := by
  have h : letφ (phi l O) (letπ : LetA O n) = (1 + letπ) ^ l - 1 := funext fun _ => phi_X l O
  rw [phiEE_toEE, h]; simp
end GlobalTheory.Cyc
end
end

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable {P : LocPrime l} {AI : LocAinf l P} {K LL : FinExt l}
  {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)}
namespace GlobalTheory.Cyc
theorem _root_.solution (g : ↥(GK K)) (hg : ∀ x ∈ E0 io, AI.actWCbHom (g : GQ l) x ∈ E0 io) {z : TW (RW LL) T}
    (hz : z ∈ FonD AI K LL io T) : TWact (AI.gRW LL (g : GQ l)) T g z ∈ FonD AI K LL io T := by
  refine mem_FonD.2 ⟨act_mem_EurT g hg (mem_FonD.1 hz).1, fun h hh => ?_⟩
  have e : h * g = g * (g⁻¹ * h * g) := by group
  have hχ : P.χQ ((g⁻¹ * h * g : ↥(GK K)) : GQ l) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hh, mul_one, ← map_mul, ← Subgroup.coe_mul,
      inv_mul_cancel, Subgroup.coe_one, map_one]
  exact (act_act_TW e z).trans (congrArg (TWact (AI.gRW LL (g : GQ l)) T g) ((mem_FonD.1 hz).2 _ hχ))
end GlobalTheory.Cyc
