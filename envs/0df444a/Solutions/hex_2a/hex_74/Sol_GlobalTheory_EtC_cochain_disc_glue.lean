-- Prove2me | solution 1 for GlobalTheory.EtC.cochain_disc_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:08.079998+00:00
-- url     : https://prove2.me/submissions/9c0f203d-4080-4574-9c91-7dddff549fc9

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
import Theorems.hex_86.hex_12.Thm_GlobalTheory_EtC_GlueDisc_map_res
import Theorems.hex_0d.hex_f9.Thm_GlobalTheory_EtC_GlueDisc_lift_spec
import Theorems.hex_7d.hex_56.Thm_GlobalTheory_EtC_GlueDisc_lift_res
import Theorems.hex_f5.hex_14.Thm_GlobalTheory_EtC_GlueDisc_fst_pull
import Theorems.hex_4f.hex_43.Thm_GlobalTheory_EtC_GlueDisc_lift_pull
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_EtC_CupSpec_ev_pull
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res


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
open GlobalTheory GlobalTheory.EtC
open GlueDisc
namespace GlobalTheory.EtC
theorem _root_.solution (R : Type) [CommRing R] (q N : ℕ) (I : Cx R) (F : PSh) (n : ℤ)
    (c : ∀ U : Scheme.{0}, F.obj (op U) → Cochain ((chains R).obj (sch.obj U ⨯ fibQ q N)) I n)
    (hc : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : F.obj (op U)),
      c V (F.map g.op x) = (Cochain.ofHom ((chains R).map (prod.map (sch.map g) (𝟙 (fibQ q N))))).comp (c U x) (zero_add n)) :
    ∃! γ : Cochain ((chains R).obj (disc.obj F ⨯ fibQ q N)) I n, ∀ (U : Scheme.{0}) (x : F.obj (op U)),
      (Cochain.ofHom ((chains R).map (prod.map (disc.map (yonedaEquiv.symm x)) (𝟙 (fibQ q N))))).comp γ (zero_add n) =
        c U x := by
  obtain ⟨γ, hγ⟩ := ev_exists (R := R) (E := disc.obj F ⨯ fibQ q N) (I := I) (n := n)
    (fun p s h V z => ev (c V (Sx.map prod.fst z)) p s h V (lift z)) (by
      intro p s h V U g z
      rw [ev_res, lift_res, map_res]
      refine (ev_pull (prod.map (sch.map g) (𝟙 (fibQ q N))) (c U (Sx.map prod.fst z)) p s h V
        (lift (Sx.res g z))).symm.trans ?_
      rw [← hc]
      rfl)
  refine ⟨γ, fun U x => ev_ext (E := sch.obj U ⨯ fibQ q N) _ _ fun p s h W y => ?_, fun γ' hγ' => ev_ext _ _ fun p s h V z => ?_⟩
  · refine (ev_pull (E' := sch.obj U ⨯ fibQ q N) (prod.map (disc.map (yonedaEquiv.symm x)) (𝟙 (fibQ q N))) γ
      p s h W y).trans ?_
    rw [hγ, fst_pull]
    refine (congrArg (fun α => ev α p s h W _) (hc W U (Sx.map prod.fst y : W ⟶ U) x)).trans ?_
    rw [ev_pull, lift_pull]
  · rw [hγ, ← hγ' V (Sx.map prod.fst z)]
    refine (congrArg (ev γ' p s h V) (lift_spec z)).symm.trans ?_
    exact (ev_pull (E' := sch.obj V ⨯ fibQ q N) _ γ' p s h V (lift z)).symm
end GlobalTheory.EtC
