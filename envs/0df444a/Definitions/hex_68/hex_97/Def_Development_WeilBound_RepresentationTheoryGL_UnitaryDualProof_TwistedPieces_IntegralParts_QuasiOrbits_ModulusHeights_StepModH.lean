-- Prove2me | Definitions.hex_68.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_StepModH
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_StepModH
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:13:39.230537+00:00
-- url     : https://prove2.me/theorems/6897c2dc-e497-5697-98ad-bd687fff2df6
-- title:
--   Step Mod H
-- statement:
--   Definitions and structural lemmas for Step Mod H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/QuasiOrbits/ModulusHeights/StepModH.lean

import Definitions.hex_22.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_ContinuousHom
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
namespace PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def StepModH : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ (t : kˣ) (p : Sp k n) (g : GL (Fin n) k),
    g ∈ Gz Z → act g p = PositivityTheory.RgUd.TP.Nil.hom t p → p.2 ≠ 0 → ∀ (K : Subgroup (GL (Fin n) k)), K ≤ GzS Z → IsOpen (((↑) : GzS Z → GL (Fin n) k) ⁻¹' (K : Set (GL (Fin n) k))) →
    IsCompact (K : Set (GL (Fin n) k)) → ∀ L : Subgroup (GL (Fin n) k), IsOpen (((↑) : GzS Z → GL (Fin n) k) ⁻¹' (L : Set (GL (Fin n) k))) →
    L ≤ K ⊓ K.map (MulAut.conj g).toMonoidHom → L.Normal' K → L.Normal' (K.map (MulAut.conj g).toMonoidHom) →
    ∀ (C U : Set (Sp k n)), IsClosed C → IsOpen U → U ∩ C = orb Z p →
    (∀ h ∈ Gz Z, ∀ q ∈ C, act h q ∈ C) → (∀ q ∈ C, PositivityTheory.RgUd.TP.Nil.hom t q ∈ C) → ∀ ξ, PositivityTheory.RgUd.TP.Nil.InvU Z ξ →
      PositivityTheory.RgUd.TP.Nil.SuppU ξ C →
      PositivityTheory.RgUd.TP.Nil.SuppU (PositivityTheory.RgUd.TP.Nil.pullH t ξ - ((modul (stab Z p) K L g : ℝ) : ℂ) • ξ) (C \ U)
end PositivityTheory.RgUd.TP.Nil.Orb


