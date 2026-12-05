-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.TrPt.glue_unif
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:31.980657+00:00
-- url     : https://prove2.me/submissions/da76ebf7-ec8f-40ab-ad11-6746b6115838

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_b9.hex_c9.Thm_GlobalTheory_Mem_SRe_TrPt_core_unif
import Theorems.hex_0d.hex_6a.Thm_GlobalTheory_RedFrame_Lv_eq
import Theorems.hex_ea.hex_c6.Thm_GlobalTheory_RedFrame_finE_iota_symm
import Theorems.hex_9c.hex_81.Thm_GlobalTheory_RedFrame_hw_eq
import Theorems.hex_d7.hex_e0.Thm_GlobalTheory_RedFrame_redFn_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
variable {D : D7}
theorem solution (I : Formalism.MainNotions.S.AutInst) (h : I = Formalism.L2.SG.InstExistsPf.instOf D) (ιE : I.E ≃+* D.host.E)
    (hιE : ∀ x, HEq (ιE x) x) (w' : HeightOneSpectrum (𝓞 I.E)) (PP : Pl D.host.E)
    (hw' : ∀ a : 𝓞 I.E, a ∈ w'.asIdeal ↔ RingOfIntegers.mapRingEquiv ιE a ∈ PP.asIdeal)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card (kP PP) = p) (iso : ZMod p ≃+* kP PP)
    (t : GA D (D.sp.Y 0)) (β : GL (Fin (Yc D 0).rank) (EAf D))
    (hFr : IsFrame (finE (Yc D 0) t * β) (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0))
    (hr : D.R.r ≤ (Yc D 0).rank) (hn : I.n = D.R.r) :
    ∃ b : Fin D.R.r → (Fin I.n → I.E), Formalism.L2.SG.Pf.RowDictPf.IsRedBasis0 I w' b ∧ ∀ k ∈ I.Kset, ∀ i,
      I.fmat k *ᵥ (fun l => Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (b i l)) -
        ∑ j, (((iso.symm (((redFn β PP (finE (Yc D 0)
          (t⁻¹ * ((Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)).symm (1, k) * t)) : GL (Fin (Yc D 0).rank) (kP PP)) :
            Matrix (Fin (Yc D 0).rank) (Fin (Yc D 0).rank) (kP PP)) (Fin.castLE hr j) (Fin.castLE hr i))).val : ℕ) :
            I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • (fun l => Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (b j l)) ∈
        Formalism.MainNotions.S.lamAf (F := I.F) (Formalism.L2.SG.Pf.RowDictPf.wLat0 I w') := by
  subst h
  have hid : ∀ x, ιE x = x := fun x => eq_of_heq (hιE x)
  obtain rfl := GlobalTheory.RedFrame.hw_eq ιE hid w' PP hw'
  have hL : IsFrame (F := (Formalism.L2.SG.InstExistsPf.instOf D).F) (finE (Yc D 0) t * β)
      (Formalism.L2.SG.InstExistsPf.instOf D).L := by
    rw [GlobalTheory.RedFrame.Lv_eq]; exact hFr
  obtain ⟨b, hb1, hb2⟩ := core_unif (Formalism.L2.SG.InstExistsPf.instOf D) w' hp hcard (finE (Yc D 0) t * β) hL iso
    D.R.r hn.symm
  refine ⟨b, hb1, fun k hk i => ?_⟩
  have hk1 : finE (Yc D 0) (t⁻¹ * ((Formalism.IndefR.RationalEmbedding.iota D).trans
      (castGA (rfl : Formalism.L2.SG.InstExistsPf.instOf D = _))).symm (1, k) * t) =
      (finE (Yc D 0) t)⁻¹ * GlobalTheory.RedFrame.finPt D k * finE (Yc D 0) t := by
    show finE (D.sp.Y 0) (t⁻¹ * ((Formalism.IndefR.RationalEmbedding.iota D).trans
      (castGA (rfl : Formalism.L2.SG.InstExistsPf.instOf D = _))).symm (1, k) * t) = _
    rw [map_mul, map_mul, map_inv]
    congr 2
    exact Units.ext (GlobalTheory.RedFrame.finE_iota_symm D k)
  have hc := GlobalTheory.RedFrame.redFn_conj (finE (Yc D 0) t) β (GlobalTheory.RedFrame.finPt D k) w'
  rw [hk1, hc]
  exact hb2 k hk i
