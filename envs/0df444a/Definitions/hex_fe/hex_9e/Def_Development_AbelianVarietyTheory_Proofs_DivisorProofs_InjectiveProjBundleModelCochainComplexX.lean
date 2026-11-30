-- Prove2me | Definitions.hex_fe.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveProjBundleModelCochainComplexX
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveProjBundleModelCochainComplexX
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:10:13.96153+00:00
-- url     : https://prove2.me/theorems/fe9e2f99-2a8a-55d1-831b-805b0ecd082d
-- title:
--   Injective Proj Bundle Model Cochain Complex X
-- statement:
--   Definitions and structural lemmas for Injective Proj Bundle Model Cochain Complex X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveProjBundleModelCochainComplexX.lean

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_a7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtaleStatement
import Definitions.hex_81.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NaturalSectionsLinearExtension
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_EtC_CupSpec_ev_pull
import Theorems.hex_4d.hex_84.Thm_GlobalTheory_EtC_secRes_res
import Theorems.hex_d4.hex_99.Thm_GlobalTheory_EtC_sxMap_comp
import Theorems.hex_1b.hex_40.Thm_GlobalTheory_EtC_sxMap_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC
open CupSpec
variable {R : Type} [CommRing R]
section Build
variable (q N : ℕ) (I : Cx R) (n : ℤ) {B : Shv R}
  (χ : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ V : Scheme.{0}, Sx (fibQ q N) p V → Sec B V →ₗ[ULift.{1} R] Sec (I.X s) V)
  (hχ : ∀ p s h (V W : Scheme.{0}) (w : W ⟶ V) (x : Sx (fibQ q N) p V) (b : Sec B V),
      Sec.res w (χ p s h V x b) = χ p s h W (x.res w) (Sec.res w b))
include hχ in
theorem buildC_exists (U : Scheme.{0}) (b : Sec B U) :
    ∃ α : Cochain ((chains R).obj (sch.obj U ⨯ fibQ q N)) I n, ∀ p s h W y,
      ev α p s h W y = χ p s h W (y.map prod.snd) (Sec.res (show W ⟶ U from y.map prod.fst) b) := by
  refine ev_exists _ (fun p s h W W' g y => ?_)
  rw [hχ, secRes_res, sxMap_res, sxMap_res]
  rfl
def cochainOfSection (U : Scheme.{0}) (b : Sec B U) : Cochain ((chains R).obj (sch.obj U ⨯ fibQ q N)) I n :=
  (buildC_exists q N I n χ hχ U b).choose
theorem buildC_ev (U : Scheme.{0}) (b : Sec B U) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (W : Scheme.{0})
    (y : Sx (sch.obj U ⨯ fibQ q N) p W) :
    ev (cochainOfSection q N I n χ hχ U b) p s h W y = χ p s h W (y.map prod.snd) (Sec.res (show W ⟶ U from y.map prod.fst) b) :=
  (buildC_exists q N I n χ hχ U b).choose_spec p s h W y
def buildMor : B.obj ⟶ cotPre R q N I n where
  app U := ModuleCat.ofHom
    { toFun := cochainOfSection q N I n χ hχ U.unop
      map_add' := fun b b' => ev_ext _ _ (fun p s h W y => by
        rw [ev_add, buildC_ev, buildC_ev, buildC_ev, Sec.res, Sec.res, Sec.res, map_add, map_add])
      map_smul' := fun r b => ev_ext _ _ (fun p s h W y => by
        rw [RingHom.id_apply, ev_smulU, buildC_ev, buildC_ev, Sec.res, Sec.res, map_smul, map_smul]) }
  naturality U U' g := by
    ext b : 2
    refine ev_ext _ _ (fun p s h W y => ?_)
    change ev (cochainOfSection q N I n χ hχ U'.unop (Sec.res g.unop b)) p s h W y =
      ev (((cotPre R q N I n).map g.unop.op).hom (cochainOfSection q N I n χ hχ U.unop b)) p s h W y
    have e2 := ev_pull (I := I) (prod.map (sch.map g.unop) (𝟙 (fibQ q N))) (cochainOfSection q N I n χ hχ U.unop b) p s h W y
    refine Eq.trans ?_ e2.symm
    rw [buildC_ev, buildC_ev, secRes_res, ← sxMap_comp, ← sxMap_comp, prod.map_snd, prod.map_fst, Category.comp_id]
    rfl
end Build
end GlobalTheory.EtC
end


