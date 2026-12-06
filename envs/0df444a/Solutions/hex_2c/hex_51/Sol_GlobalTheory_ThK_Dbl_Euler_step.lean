-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:25.282109+00:00
-- url     : https://prove2.me/submissions/b1955b70-1e13-4c13-85e4-5fed2567fb75

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_1d.hex_64.Thm_GlobalTheory_ThK_Dbl_Euler_cont_prj
import Theorems.hex_5d.hex_01.Thm_GlobalTheory_ThK_Dbl_Euler_factor
import Theorems.hex_8c.hex_2f.Thm_GlobalTheory_ThK_Dbl_Euler_int_mul_ne
import Theorems.hex_06.hex_e9.Thm_GlobalTheory_ThK_Dbl_Euler_int_prj
import Theorems.hex_53.hex_03.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_int
import Theorems.hex_71.hex_a5.Thm_GlobalTheory_ThK_Dbl_Euler_lcsc_UA
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_ThK_Dbl_Euler_lcsc_loc
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ThK_Dbl_Euler_mem_loc
import Theorems.hex_e8.hex_bd.Thm_GlobalTheory_ThK_Dbl_Euler_off_of
import Theorems.hex_34.hex_10.Thm_GlobalTheory_ThK_Dbl_Euler_prj_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {Y : Spc F E n} {v : Pl F}
theorem solution (hL : Y.L.IsLattice E) {μ : Measure (UA σ Y.J)} (hμ : μ.IsHaarMeasure) {ν : Measure (locGrp σ Y v)}
    (hν : ν.IsHaarMeasure) (h1 : ν {g | IntAt v g.1} = 1) {f l : UA σ Y.J → ℂ} (hf : Integrable f μ)
    (hl : ∀ u ∈ locGrp σ Y v, ∀ g, OffAt v g → f (u * g) = l u * f g) (hl1 : ∀ u ∈ locGrp σ Y v, IntAt v u → l u = 1)
    {P : Set (Pl F)} (hv : v ∉ P) :
    ∫ g in {g | ∀ u ∈ P, IntAt u g}, f g ∂μ = (∫ u, l u.1 ∂ν) * ∫ g in {g | ∀ u ∈ insert v P, IntAt u g}, f g ∂μ := by
  obtain ⟨a1, a2, a3⟩ := lcsc_UA σ Y.J
  obtain ⟨b1, b2⟩ := lcsc_loc (σ := σ) (Y := Y) v
  have mA : MeasurableSet {g : UA σ Y.J | ∀ u ∈ P, IntAt u g} := by
    simp only [Set.setOf_forall]
    exact (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_int hL u).measurableSet
  rw [factor (ν := ν) (K := (intGrp σ Y v).subgroupOf (locGrp σ Y v)) (l := fun u => l u.1)
    ((isClosed_int hL v).preimage continuous_subtype_val).measurableSet h1 (locGrp σ Y v).subtype continuous_subtype_val
    (fun g => ⟨prj v g, prj_mem g⟩) (cont_prj.subtype_mk _)
    (fun u g => Subtype.ext ((map_mul _ _ _).trans (congrArg (· * prj v g) (mem_loc.1 u.2)))) hf
    (fun u g h => hl u u.2 g (off_of (congrArg Subtype.val h))) (fun u hu => hl1 u u.2 hu) mA
    (fun u g => forall₂_congr fun w hw => int_mul_ne (fun e : w = v => hv (e ▸ hw)) u.2 g)]
  congr 3
  ext g
  rw [Set.mem_setOf_eq, Set.forall_mem_insert, and_comm]
  exact and_congr_right' int_prj
