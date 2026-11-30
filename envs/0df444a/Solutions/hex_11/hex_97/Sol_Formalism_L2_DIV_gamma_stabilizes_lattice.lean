-- Prove2me | solution 1 for Formalism.L2.DIV.gamma_stabilizes_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:23:02.976381+00:00
-- url     : https://prove2.me/submissions/c6a5b369-6f8d-4136-9db0-eab7881421f5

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
import Theorems.hex_82.hex_bd.Thm_Formalism_L2_DIV_conjIn_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_63.hex_17.Thm_Formalism_UG_P_global_lattice_equiv_holds
import Theorems.hex_28.hex_d3.Thm_Formalism_UG_P_stabilizer_group_map_holds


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
theorem _root_.solution : GamStabLat := by
  intro F E _ _ _ _ _ _ hc n J L K hK c γ hγ
  set y : GL (Fin n) (E ⊗[F] Af F) := ((rep c : UA hc J) : GL (Fin n) (E ⊗[F] Af F)) with hy
  have hk : y⁻¹ * bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E) * y ∈ K := by
    have : conjIn hc J y γ ∈ K := hγ
    rwa [conjIn_apply] at this
  have hequiv := Formalism.UG.P.global_lattice_equiv_holds F E (Fin n) L (γ : GL (Fin n) E) y
    ((y⁻¹ * bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E) * y)⁻¹) (Subgroup.inv_mem _ (hK hk))
  have e : bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E) * y *
      (y⁻¹ * bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E) * y)⁻¹ = y := by group
  rw [e] at hequiv
  rw [Formalism.UG.P.stabilizer_group_map_holds E (𝓞 E) (Fin n) (latAt L c) (γ : GL (Fin n) E)]
  exact hequiv.symm
end Formalism.L2.DIV
