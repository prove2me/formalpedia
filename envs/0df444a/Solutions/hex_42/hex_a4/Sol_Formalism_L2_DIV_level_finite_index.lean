-- Prove2me | solution 1 for Formalism.L2.DIV.level_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:08:50.842377+00:00
-- url     : https://prove2.me/submissions/fc4de773-20af-405d-8b81-30a6c8219a20

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_ce.hex_ba.Thm_Formalism_L2_DIV_mem_princAt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution : KgFiniteIndex := by
  intro F E _ _ _ _ _ _ hc n J β T
  have hfin : Finite (∀ PP : ↥T, GL (Fin n) (kP PP.1)) := by
    have : ∀ PP : ↥T, Finite (GL (Fin n) (kP PP.1)) := fun PP => inferInstance
    infer_instance
  have hker : (Kg hc J β T).subgroupOf (UA hc J ⊓ St β) = (redT hc J β T).ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · intro hx
      have h1 : (x : GL (Fin n) (E ⊗[F] Af F)) ∈ ⨅ PP ∈ T, princAt β PP := hx.2
      funext PP
      have h2 := (mem_princAt.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h1 PP.1) PP.2)).2
      unfold redFn at h2
      rw [extendOne_of_mem _ x.2.2] at h2
      exact h2
    · intro hx
      refine ⟨x.2, Subgroup.mem_iInf.2 fun PP => Subgroup.mem_iInf.2 fun hP => mem_princAt.2 ⟨x.2.2, ?_⟩⟩
      unfold redFn
      rw [extendOne_of_mem _ x.2.2]
      exact congrFun hx ⟨PP, hP⟩
  unfold Subgroup.relIndex
  rw [hker]
  have : Finite (↥(UA hc J ⊓ St β) ⧸ (redT hc J β T).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (redT hc J β T)).toEquiv.symm
  exact Subgroup.index_ne_zero_of_finite
end Formalism.L2.DIV
