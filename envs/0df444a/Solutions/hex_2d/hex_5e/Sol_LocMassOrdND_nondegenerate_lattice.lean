-- Prove2me | solution 1 for LocMassOrdND.nondegenerate_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:40.859423+00:00
-- url     : https://prove2.me/submissions/3bf86c1a-8ea5-4382-b96a-f5939195da7f

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_a5.hex_b0.Thm_LocMassOrdND_isOpen_Kv
import Theorems.hex_ca.hex_fb.Thm_LocMassOrdND_one_mem_Kv
import Theorems.hex_4b.hex_f1.Thm_LocMassOrdND_isCompact_Kv
import Theorems.hex_d2.hex_f3.Thm_LocMassOrdND_stabilizer_isClosed
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE
import Theorems.hex_76.hex_f2.Thm_LocMassOrdSF_t2_tensor_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace LocMassOrdND
theorem _root_.solution : LocMassOrdW.NonDegLat := by
  intro F E _ _ _ _ _ σ n J ψ v r P Λ μG μS μS0 y h hL
  have := LocMassOrdSF.t2_tensor_product (F := F) (E := E) (Fv F v)
  have hSD : IsSDLoc σ J v Λ := h.2.2.1
  have hμ : μS0.IsHaarMeasure := h.2.2.2.2.2.2.1
  have hKo := isOpen_Kv σ J v Λ hSD hL.1
  have hKc := isCompact_Kv σ J v Λ hSD hL.1
  have hc : Continuous (fun s : S0 (Fv F v) σ J P => y * (s : HA (Fv F v) σ J) * y⁻¹) :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hO : IsOpen (LocMassOrdW.stabilizerConjugateCompact σ J v P Λ y) := hKo.preimage hc
  have hne : (LocMassOrdW.stabilizerConjugateCompact σ J v P Λ y).Nonempty := by
    refine ⟨1, ?_⟩
    show y * ((1 : S0 (Fv F v) σ J P) : HA (Fv F v) σ J) * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v
    rw [OneMemClass.coe_one, mul_one, mul_inv_cancel]
    exact one_mem_Kv σ J v Λ
  have hcpt : IsCompact (LocMassOrdW.stabilizerConjugateCompact σ J v P Λ y) := by
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' LocMassOrdW.stabilizerConjugateCompact σ J v P Λ y =
        (S0 (Fv F v) σ J P : Set (HA (Fv F v) σ J)) ∩
          (fun k => y⁻¹ * k * y) '' Formalism.L2.SG.TypedSets.Kv σ J Λ v := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s.2, y * (s : HA (Fv F v) σ J) * y⁻¹, hs, ?_⟩
        group
      · rintro ⟨hx, k, hk, rfl⟩
        refine ⟨⟨_, hx⟩, ?_, rfl⟩
        show y * (y⁻¹ * k * y) * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v
        have e2 : y * (y⁻¹ * k * y) * y⁻¹ = k := by group
        rw [e2]
        exact hk
    rw [e]
    exact (hKc.image ((continuous_const.mul continuous_id).mul continuous_const)).inter_left
      (stabilizer_isClosed σ J v P)
  exact ENNReal.toReal_ne_zero.mpr ⟨hO.measure_ne_zero μS0 hne, hcpt.measure_lt_top.ne⟩
end LocMassOrdND
