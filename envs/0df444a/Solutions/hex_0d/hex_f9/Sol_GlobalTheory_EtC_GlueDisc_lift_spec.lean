-- Prove2me | solution 1 for GlobalTheory.EtC.GlueDisc.lift_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:45.955566+00:00
-- url     : https://prove2.me/submissions/72d453db-62c2-4c16-a811-afa7a11dc13a

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
import Theorems.hex_a0.hex_45.Thm_GlobalTheory_EtC_GlueDisc_prod_ext
import Theorems.hex_20.hex_1e.Thm_GlobalTheory_EtC_GlueDisc_mk_fst
import Theorems.hex_b1.hex_cc.Thm_GlobalTheory_EtC_GlueDisc_mk_snd
import Theorems.hex_22.hex_52.Thm_GlobalTheory_EtC_GlueDisc_map_prodMap_fst
import Theorems.hex_11.hex_cc.Thm_GlobalTheory_EtC_GlueDisc_map_prodMap_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc
variable {F : PSh} {B : Spc}
namespace GlobalTheory.EtC.GlueDisc
theorem _root_.solution {k : ℕ} {V : Scheme.{0}} (z : Sx (disc.obj F ⨯ B) k V) :
    Sx.map (E := sch.obj V ⨯ B) (prod.map (disc.map (yonedaEquiv.symm (Sx.map prod.fst z))) (𝟙 B)) (lift z) = z := by
  apply prod_ext
  · have h := map_prodMap_fst (A := sch.obj V)
      (show sch.obj V ⟶ disc.obj F from disc.map (yonedaEquiv.symm (Sx.map prod.fst z))) (𝟙 B) (lift z)
    rw [lift, mk_fst] at h
    refine h.trans ?_
    change F.map (𝟙 V).op (Sx.map prod.fst z) = _
    rw [op_id, FunctorToTypes.map_id_apply]
    rfl
  · have h := map_prodMap_snd (A := sch.obj V)
      (show sch.obj V ⟶ disc.obj F from disc.map (yonedaEquiv.symm (Sx.map prod.fst z))) (𝟙 B) (lift z)
    rw [lift, mk_snd] at h
    exact h
end GlobalTheory.EtC.GlueDisc
