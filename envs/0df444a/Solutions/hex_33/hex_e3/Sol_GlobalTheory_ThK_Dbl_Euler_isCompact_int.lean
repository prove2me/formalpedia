-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.isCompact_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:55:05.876072+00:00
-- url     : https://prove2.me/submissions/3ca3868f-fd28-47ad-be74-dd27868368fd

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_b6.hex_ab.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
import Theorems.hex_17.hex_c3.Thm_GlobalTheory_ThK_Dbl_Euler_exists_cpt
import Theorems.hex_53.hex_03.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_int
import Theorems.hex_69.hex_fd.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_loc
import Theorems.hex_dd.hex_bf.Thm_GlobalTheory_ThK_Dbl_Euler_t2Space_cm_host_adeles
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
  {Y : Spc F E n} {v : Pl F}
theorem solution (hL : Y.L.IsLattice E) (v : Pl F) : IsCompact {g : locGrp σ Y v | IntAt v g.1} := by
  obtain ⟨C, hC, h⟩ := exists_cpt (σ := σ) hL v
  have := t2Space_cm_host_adeles (F := F) (E := E)
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hs : Continuous (cA σ : AE F E → AE F E) := IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
  have hv : Continuous fun g : GL (Fin n) (AE F E) => (g : Matrix (Fin n) (Fin n) (AE F E)) := Units.continuous_val
  have hc : IsClosed (UG (cA σ) (incM F Y.J) : Set (GL (Fin n) (AE F E))) :=
    isClosed_eq ((hv.matrix_transpose.matrix_mul continuous_const).matrix_mul (hv.matrix_map hs)) continuous_const
  have e := (Units.isClosedEmbedding_embedProduct.comp hc.isClosedEmbedding_subtypeVal).comp
    (isClosed_loc (σ := σ) (Y := Y) (v := v)).isClosedEmbedding_subtypeVal
  refine (e.isCompact_preimage (hC.prod (hC.image MulOpposite.continuous_op))).of_isClosed_subset
    ((isClosed_int hL v).preimage continuous_subtype_val) fun g hg => ⟨h _ g.2 hg, _, h _ (inv_mem g.2) ?_, rfl⟩
  exact (intGrp σ Y v).inv_mem hg
