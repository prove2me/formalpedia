-- Prove2me | Definitions.hex_15.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsBijectiveCohomologyClassProductAdjunction
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsBijectiveCohomologyClassProductAdjunction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:51.957205+00:00
-- url     : https://prove2.me/theorems/155d416c-be1f-5609-9502-7c4a5e9598e8
-- title:
--   Exists Bijective Cohomology Class Product Adjunction
-- statement:
--   Definitions and structural lemmas for Exists Bijective Cohomology Class Product Adjunction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsBijectiveCohomologyClassProductAdjunction.lean

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_3d.hex_2b.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_basic_properties
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
namespace UpperTheory.Adj
section Gen
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
end Gen
theorem map_res {A B : Spc} (f : A ⟶ B) {p : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx A p U) :
    (x.res g).map f = (x.map f).res g :=
  FunctorToTypes.naturality (f.app (op (SimplexCategory.mk p))) g.op x
def evF (p : ℕ) (T : Scheme.{0}) : Spc ⥤ Type :=
  (evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk p)) ⋙ (evaluation Scheme.{0}ᵒᵖ Type).obj (op T)
theorem pair_bij (A B : Spc) (p : ℕ) (T : Scheme.{0}) :
    Function.Bijective (fun y : Sx (A ⨯ B) p T => ((y.map prod.fst : Sx A p T), (y.map prod.snd : Sx B p T))) := by
  haveI : PreservesLimit (pair A B) (evF p T) := by unfold evF; infer_instance
  let e := PreservesLimitPair.iso (evF p T) A B ≪≫ Types.binaryProductIso _ _
  have h : (fun y : Sx (A ⨯ B) p T => ((y.map prod.fst : Sx A p T), (y.map prod.snd : Sx B p T))) = e.hom := by
    funext y
    refine Prod.ext ?_ ?_
    · exact (ConcreteCategory.congr_hom (prodComparison_fst (evF p T) A B) y).symm
    · exact (ConcreteCategory.congr_hom (prodComparison_snd (evF p T) A B) y).symm
  rw [h]
  exact (isIso_iff_bijective _).1 inferInstance
end UpperTheory.Adj
noncomputable section
namespace UpperTheory.Adj
variable {R : Type} [CommRing R] {W : Scheme.{0}} {E : Spc}
def fstW {p : ℕ} {T : Scheme.{0}} (y : Sx (sch.obj W ⨯ E) p T) : T ⟶ W := y.map prod.fst
def sndE {p : ℕ} {T : Scheme.{0}} (y : Sx (sch.obj W ⨯ E) p T) : Sx E p T := y.map prod.snd
theorem pair_ext {p : ℕ} {T : Scheme.{0}} {y y' : Sx (sch.obj W ⨯ E) p T}
    (h1 : fstW y = fstW y') (h2 : sndE y = sndE y') : y = y' :=
  (pair_bij (sch.obj W) E p T).1 (Prod.ext h1 h2)
theorem exists_fst_eq_and_snd_eq {p : ℕ} {T : Scheme.{0}} (g : T ⟶ W) (x : Sx E p T) :
    ∃ y : Sx (sch.obj W ⨯ E) p T, fstW y = g ∧ sndE y = x := by
  obtain ⟨y, hy⟩ := (pair_bij (sch.obj W) E p T).2 (show Sx (sch.obj W) p T × Sx E p T from (g, x))
  exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
def mkP {p : ℕ} {T : Scheme.{0}} (g : T ⟶ W) (x : Sx E p T) : Sx (sch.obj W ⨯ E) p T :=
  (exists_fst_eq_and_snd_eq g x).choose
theorem fst_mkP {p : ℕ} {T : Scheme.{0}} (g : T ⟶ W) (x : Sx E p T) : fstW (mkP g x) = g :=
  (exists_fst_eq_and_snd_eq g x).choose_spec.1
theorem snd_mkP {p : ℕ} {T : Scheme.{0}} (g : T ⟶ W) (x : Sx E p T) : sndE (mkP g x) = x :=
  (exists_fst_eq_and_snd_eq g x).choose_spec.2
theorem fst_res {p : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (y : Sx (sch.obj W ⨯ E) p U) :
    fstW (y.res g) = g ≫ fstW y := map_res prod.fst g y
theorem snd_res {p : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (y : Sx (sch.obj W ⨯ E) p U) :
    sndE (y.res g) = (sndE y).res g := map_res prod.snd g y
theorem sx_res_res {A : Spc} {p : ℕ} {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : Sx A p Z) :
    (x.res b).res a = x.res (a ≫ b) := by
  simp [Sx.res]
theorem sx_res_id {A : Spc} {p : ℕ} {X : Scheme.{0}} (x : Sx A p X) : x.res (𝟙 X) = x := by
  simp [Sx.res]
theorem res_res {F : Shv R} {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : Sec F Z) :
    Sec.res a (Sec.res b x) = Sec.res (a ≫ b) x := by
  rw [Sec.res, Sec.res, Sec.res, op_comp, F.obj.map_comp]
  rfl
theorem res_id {F : Shv R} {X : Scheme.{0}} (x : Sec F X) : Sec.res (𝟙 X) x = x := by
  rw [Sec.res, op_id, F.obj.map_id]
  rfl
def upL (I : Cx R) {T : Scheme.{0}} (g : T ⟶ W) (s : ℤ) : Sec ((Bc W I).X s) T →+ Sec (I.X s) T where
  toFun a := Sec.res (prod.lift g (𝟙 T)) (show Sec (I.X s) (W ⨯ T) from a)
  map_zero' := map_zero ((I.X s).obj.map (prod.lift g (𝟙 T)).op).hom
  map_add' a b := map_add ((I.X s).obj.map (prod.lift g (𝟙 T)).op).hom a b
theorem upL_nat (I : Cx R) {V U : Scheme.{0}} (g : V ⟶ U) (h : U ⟶ W) (s : ℤ) (a : Sec ((Bc W I).X s) U) :
    Sec.res g (upL I h s a) = upL I (g ≫ h) s (Sec.res g a) := by
  change Sec.res g (Sec.res (prod.lift h (𝟙 U)) (show Sec (I.X s) (W ⨯ U) from a)) =
    Sec.res (prod.lift (g ≫ h) (𝟙 V)) (Sec.res (Limits.prod.map (𝟙 W) g) (show Sec (I.X s) (W ⨯ U) from a))
  have e : g ≫ prod.lift h (𝟙 U) = prod.lift (g ≫ h) (𝟙 V) ≫ Limits.prod.map (𝟙 W) g := by
    apply Limits.prod.hom_ext <;> simp
  rw [res_res, res_res, e]
theorem upL_res (I : Cx R) {T : Scheme.{0}} (s : ℤ) (a : Sec ((Bc W I).X s) T) :
    upL I (prod.fst : W ⨯ T ⟶ W) s (Sec.res (prod.snd : W ⨯ T ⟶ T) a) = a := by
  change Sec.res (prod.lift (prod.fst : W ⨯ T ⟶ W) (𝟙 (W ⨯ T)))
    (Sec.res (Limits.prod.map (𝟙 W) (prod.snd : W ⨯ T ⟶ T)) (show Sec (I.X s) (W ⨯ T) from a)) = a
  rw [res_res]
  have : prod.lift (prod.fst : W ⨯ T ⟶ W) (𝟙 (W ⨯ T)) ≫ Limits.prod.map (𝟙 W) (prod.snd : W ⨯ T ⟶ T) = 𝟙 _ := by
    apply Limits.prod.hom_ext <;> simp
  rw [this, res_id]
theorem ev_nat' {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E p U) :
    Sec.res g (ev α p s h U x) = ev α p s h V (x.res g) :=
  (GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).2.1 α p s h V U g x
theorem ev_ext' {E : Spc} {I : Cx R} {n : ℤ} {α β : Cochain ((chains R).obj E) I n}
    (h : ∀ p s h U x, ev α p s h U x = ev β p s h U x) : α = β :=
  (GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).2.2.1 α β h
theorem up_ex {I : Cx R} {n : ℤ} (γ : Cochain ((chains R).obj E) (Bc W I) n) :
    ∃ β : Cochain ((chains R).obj (sch.obj W ⨯ E)) I n,
      ∀ p s h T y, ev β p s h T y = upL I (fstW y) s (ev γ p s h T (sndE y)) :=
  GlobalTheory.T.exists_cochain_ev_eq_of_natural' R (fun p s h T y => upL I (fstW y) s (ev γ p s h T (sndE y))) (by
    intro p s h V U g y
    rw [upL_nat, ev_nat', fst_res, snd_res])
theorem down_ex {I : Cx R} {n : ℤ} (β : Cochain ((chains R).obj (sch.obj W ⨯ E)) I n) :
    ∃ γ : Cochain ((chains R).obj E) (Bc W I) n, ∀ p s h T x, ev γ p s h T x =
      (show Sec ((Bc W I).X s) T from ev β p s h (W ⨯ T) (mkP prod.fst (x.res prod.snd))) :=
  GlobalTheory.T.exists_cochain_ev_eq_of_natural' R (fun p s h T x =>
               (show Sec ((Bc W I).X s) T from ev β p s h (W ⨯ T) (mkP prod.fst (x.res prod.snd)))) (by
    intro p s h V U g x
    change Sec.res (Limits.prod.map (𝟙 W) g) (ev β p s h (W ⨯ U) (mkP prod.fst (x.res prod.snd))) =
      ev β p s h (W ⨯ V) (mkP prod.fst ((x.res g).res prod.snd))
    rw [ev_nat']
    congr 1
    apply pair_ext
    · rw [fst_res, fst_mkP, fst_mkP]
      simp
    · rw [snd_res, snd_mkP, snd_mkP, sx_res_res, sx_res_res]
      simp)
def up {I : Cx R} {n : ℤ} (γ : Cochain ((chains R).obj E) (Bc W I) n) :
    Cochain ((chains R).obj (sch.obj W ⨯ E)) I n := (up_ex γ).choose
theorem ev_up {I : Cx R} {n : ℤ} (γ : Cochain ((chains R).obj E) (Bc W I) n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (T : Scheme.{0}) (y : Sx (sch.obj W ⨯ E) p T) :
    ev (up γ) p s h T y = upL I (fstW y) s (ev γ p s h T (sndE y)) :=
  (up_ex γ).choose_spec p s h T y
def down {I : Cx R} {n : ℤ} (β : Cochain ((chains R).obj (sch.obj W ⨯ E)) I n) :
    Cochain ((chains R).obj E) (Bc W I) n := (down_ex β).choose
theorem ev_down {I : Cx R} {n : ℤ} (β : Cochain ((chains R).obj (sch.obj W ⨯ E)) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (T : Scheme.{0}) (x : Sx E p T) :
    ev (down β) p s h T x =
      (show Sec ((Bc W I).X s) T from ev β p s h (W ⨯ T) (mkP prod.fst (x.res prod.snd))) :=
  (down_ex β).choose_spec p s h T x
theorem up_down {I : Cx R} {n : ℤ} (β : Cochain ((chains R).obj (sch.obj W ⨯ E)) I n) :
    up (down β) = β := by
  apply ev_ext'
  intro p s h T y
  rw [ev_up, ev_down]
  change Sec.res (prod.lift (fstW y) (𝟙 T)) (ev β p s h (W ⨯ T) (mkP prod.fst ((sndE y).res prod.snd))) = _
  rw [ev_nat']
  congr 1
  apply pair_ext
  · rw [fst_res, fst_mkP]
    exact prod.lift_fst _ _
  · rw [snd_res, snd_mkP, sx_res_res, prod.lift_snd, sx_res_id]
theorem down_up {I : Cx R} {n : ℤ} (γ : Cochain ((chains R).obj E) (Bc W I) n) :
    down (up γ) = γ := by
  apply ev_ext'
  intro p s h T x
  rw [ev_down]
  change ev (up γ) p s h (W ⨯ T) (mkP prod.fst (x.res prod.snd)) = _
  rw [ev_up, fst_mkP, snd_mkP, ← ev_nat']
  exact upL_res I s _
theorem up_add {I : Cx R} {n : ℤ} (a b : Cochain ((chains R).obj E) (Bc W I) n) :
    up (a + b) = up a + up b := by
  apply ev_ext'
  intro p s h T y
  rw [(GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).1 (up a) (up b) p s h T y |>.1, ev_up, ev_up, ev_up,
    ((GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties R).1 a b p s h T (sndE y)).1, map_add]
def upE (W : Scheme.{0}) (I : Cx R) (E : Spc) (n : ℤ) :
    Cochain ((chains R).obj E) (Bc W I) n ≃+ Cochain ((chains R).obj (sch.obj W ⨯ E)) I n where
  toFun := up
  invFun := down
  left_inv := down_up
  right_inv := up_down
  map_add' := up_add
end UpperTheory.Adj
end


