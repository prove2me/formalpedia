-- Prove2me | Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:19:34.072692+00:00
-- url     : https://prove2.me/theorems/688ae7a3-d1e2-5bf5-81d7-2cf3fdb3deeb
-- title:
--   Form All
-- statement:
--   Definitions and structural lemmas for Form All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.FormAllPf
open MeasureTheory Set
open scoped ENNReal
section Gen
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
def invSigma {G : Type*} [Group G] (m0 : MeasurableSpace G) (R : Set G) : MeasurableSpace G where
  MeasurableSet' := fun B => MeasurableSet[m0] B ∧ ∀ r ∈ R, (fun x => r * x) ⁻¹' B = B
  measurableSet_empty := ⟨@MeasurableSet.empty G m0, fun r _ => preimage_empty⟩
  measurableSet_compl := fun B hB => ⟨hB.1.compl, fun r hr => by rw [preimage_compl, hB.2 r hr]⟩
  measurableSet_iUnion := fun B hB => ⟨MeasurableSet.iUnion fun i => (hB i).1,
    fun r hr => by rw [preimage_iUnion]; exact iUnion_congr fun i => (hB i).2 r hr⟩
end Gen
end Formalism.L2.SG.Pf.FormAllPf
namespace Formalism.L2.SG.Pf
open MeasureTheory Set Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
  NumberField
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def FormAllC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (μR ν : Measure X.B.I.Ginf) (K : Set X.B.I.Ginf),
    (∀ r ∈ Rset t, X.psiInfU u r = X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)) →
    IsHaarOnSet X.B.I (Rset t) μR → IsQuotMeasS X.B.I μR ν →
    MeasurableSet K → (∀ r ∈ Rset t, ∃! s, s ∈ ROinf t ∧ s * r ∈ K) →
    haveI := FiniteDimensional.complete ℂ (X.Vpi u)
    OOt t = (μR K).toReal • OO ν Set.univ (X.Wu u) (X.Wu u') t.pt.1
end Formalism.L2.SG.Pf


