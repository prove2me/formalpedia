-- Prove2me | Definitions.hex_ae.hex_8a.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColim
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveColim
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:00:25.082979+00:00
-- url     : https://prove2.me/theorems/ae8a0ce9-9a4a-5178-ae47-46cec07ff4df
-- title:
--   A sheaf as the colimit of its sections supported at finitely many closed points
-- statement:
--   For a scheme $X$ and an abelian étale sheaf $R$:
--   - `CPt X`: the closed points; for a finite set $S$ of them, `ptsF S` its underlying points and `openS S` the open complement;
--   - `rhoS S` $:R\to j_*j^*R$ the restriction to `openS S`, and `Dobj S` its kernel, the sections supported on $S$;
--   - `Dmap`, `Ddiag`: these kernels form a diagram indexed by finite sets of closed points, and `Dcocone` the cocone to $R$.
--   Also: kernels of étale sheaves are computed on sections (`exists_kernel_sec`, `injective_kernel_sec`), and vanishing of $\mathrm{Ext}$ transfers along isomorphisms.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_55.hex_59.Def_WeilConjectures_Etale_CohColimEtale
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_71.hex_78.Def_WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp
import Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A sheaf as the colimit of its sections supported at finitely many closed points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

lemma exists_kernel_sec {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B) (V : X.Etale)
    (a : ToType (A.obj.obj (op V))) (ha : f.hom.app (op V) a = 0) :
    ∃ y, (kernel.ι f).hom.app (op V) y = a := by
  let E := sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1} ⋙
    (evaluation (X.Etale)ᵒᵖ Ab.{1}).obj (op V)
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hex : (S.map E).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ (kernelIsKernel f) E)
  exact (ShortComplex.ab_exact_iff _).mp hex a ha

lemma injective_kernel_sec {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B) (V : X.Etale) :
    Function.Injective ((kernel.ι f).hom.app (op V)) :=
  Cech.sections_injective (kernel.ι f) V

lemma subsingleton_ext_of_iso {A F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (n : ℕ)
    [Subsingleton (Ext A G n)] : Subsingleton (Ext A F n) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : Ext A F n, z = (z.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv)
      (add_zero n) := fun z ↦ by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  rw [h x, h y, Subsingleton.elim (x.comp (Ext.mk₀ e.hom) (add_zero n))
    (y.comp (Ext.mk₀ e.hom) (add_zero n))]

lemma subsingleton_ext_top_of_H (F : SmallEtaleAbelianSheaf X) (n : ℕ) [Subsingleton (F.H n)] :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) F n) := by
  let e := freeSheafTerminalIso (Scheme.smallEtaleTopology X) (termIsTerminal X)
  have hinj : Function.Injective fun x : Ext (freeSheaf (Scheme.smallEtaleTopology X)
      (topEtale X)) F n ↦ (Ext.mk₀ e.inv).comp x (zero_add n) := by
    intro x y hxy
    have := congr_arg (fun z ↦ (Ext.mk₀ e.hom).comp z (zero_add n)) hxy
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp] at this
    exact this
  exact ⟨fun x y ↦ hinj (Subsingleton.elim _ _)⟩

variable (X) in

/-- The closed points of `X`, as a type. -/
abbrev CPt : Type 1 := ULift.{1} {x : X // IsClosed ({x} : Set X)}

open Classical in

/-- The underlying finite set of points of a finite set of closed points. -/
def ptsF (S : Finset (CPt X)) : Finset X := S.image fun y ↦ y.down.1

lemma ptsF_closed (S : Finset (CPt X)) : ∀ x ∈ ptsF S, IsClosed ({x} : Set X) := by
  intro x hx
  classical
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
  exact y.down.2

lemma ptsF_mono {S T : Finset (CPt X)} (h : S ≤ T) : ptsF S ⊆ ptsF T := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨y, h hy, rfl⟩

/-- The open complement of a finite set of closed points. -/
def openS (S : Finset (CPt X)) : X.Opens :=
  ⟨((ptsF S : Set X))ᶜ, by
    have e : (ptsF S : Set X) = ⋃ x ∈ ptsF S, {x} := by ext; simp
    have hc : IsClosed (ptsF S : Set X) := by
      rw [e]
      exact isClosed_biUnion_finset fun x hx ↦ ptsF_closed S x hx
    exact hc.isOpen_compl⟩

variable (R : SmallEtaleAbelianSheaf X)

/-- The unit `R ⟶ j_* j^* R` for the inclusion `j` of `openS S`. -/
abbrev rhoS (S : Finset (CPt X)) :
    R ⟶ (smallEtalePushforward (openS S).ι).obj ((restr (openS S).ι).obj R) :=
  (restrAdj (openS S).ι).unit.app R

/-- The subsheaf of sections of `R` supported on the finite set `S` of closed points. -/
abbrev Dobj (S : Finset (CPt X)) : SmallEtaleAbelianSheaf X := kernel (rhoS R S)

set_option maxHeartbeats 800000 in

lemma rhoS_eq_zero_iff (S : Finset (CPt X)) (V : X.Etale) (a : ToType (R.obj.obj (op V))) :
    (rhoS R S).hom.app (op V) a = 0 ↔
      ∀ (T : X.Etale) (m : T ⟶ V), (∀ t, T.hom t ∉ ptsF S) → R.obj.map m.op a = 0 := by
  let ι := (openS S).ι
  let cV := (etaleMapAdj ι).counit.app V
  have hρ : (rhoS R S).hom.app (op V) a = R.obj.map cV.op a := rfl
  have hcV : cV.left = pullback.fst V.hom ι := rfl
  rw [hρ]
  constructor
  · intro h T m hT
    have hr : Set.range T.hom ⊆ Set.range ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hT t
    let l := IsOpenImmersion.lift ι T.hom hr
    have hl : l ≫ ι = T.hom := IsOpenImmersion.lift_fac _ _ _
    have hcond : m.left ≫ V.hom = l ≫ ι := by rw [hl]; exact MorphismProperty.Over.w m
    let m' : T ⟶ (etaleMap ι).obj ((smallEtaleBaseChange ι).obj V) :=
      MorphismProperty.Over.homMk (pullback.lift m.left l hcond : T.left ⟶ pullback V.hom ι) (by
        change pullback.lift m.left l hcond ≫ pullback.snd V.hom ι ≫ ι = T.hom
        rw [pullback.lift_snd_assoc, hl]) trivial
    have hm : m = m' ≫ cV := by
      refine MorphismProperty.Over.Hom.ext ?_
      change m.left = pullback.lift m.left l hcond ≫ cV.left
      rw [hcV, pullback.lift_fst]
    have e : R.obj.map m.op a = R.obj.map m'.op (R.obj.map cV.op a) := by
      rw [hm, op_comp, Functor.map_comp]
      rfl
    rw [e, h, map_zero]
  · intro h
    refine h _ cV fun t ht ↦ ?_
    have hmem : ι ((pullback.snd V.hom ι) t) ∈ Set.range ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at hmem
    change ι ((pullback.snd V.hom ι) t) ∈ (ptsF S : Set X) at ht
    exact hmem ht

/-- Inclusion `Dobj R S ⟶ Dobj R T` for `S ⊆ T`. -/
def Dmap {S T : Finset (CPt X)} (h : S ≤ T) : Dobj R S ⟶ Dobj R T :=
  kernel.lift (rhoS R T) (kernel.ι (rhoS R S)) (by
    ext V y
    change (rhoS R T).hom.app V ((kernel.ι (rhoS R S)).hom.app V y) = 0
    refine (rhoS_eq_zero_iff R T V.unop _).2 fun W m hW ↦ ?_
    have h0 : (rhoS R S).hom.app V ((kernel.ι (rhoS R S)).hom.app V y) = 0 := by
      change ((kernel.ι (rhoS R S) ≫ rhoS R S).hom.app V) y = 0
      rw [kernel.condition]
      exact TorsionColim.zero_hom_apply V y
    exact (rhoS_eq_zero_iff R S V.unop _).1 h0 W m fun t ht ↦ hW t (ptsF_mono h ht))

@[reassoc (attr := simp)]
lemma Dmap_ι {S T : Finset (CPt X)} (h : S ≤ T) :
    Dmap R h ≫ kernel.ι (rhoS R T) = kernel.ι (rhoS R S) :=
  kernel.lift_ι _ _ _

/-- The diagram `S ↦ Dobj R S` over finite sets of closed points. -/
def Ddiag : Finset (CPt X) ⥤ SmallEtaleAbelianSheaf X where
  obj S := Dobj R S
  map h := Dmap R (leOfHom h)
  map_id S := (cancel_mono (kernel.ι (rhoS R S))).1 (by simp)
  map_comp f g := (cancel_mono (kernel.ι _)).1 (by simp)

/-- The cocone from `Ddiag R` to `R`. -/
def Dcocone : Cocone (Ddiag R) where
  pt := R
  ι :=
    { app S := kernel.ι (rhoS R S)
      naturality _ _ h := by
        change Dmap R (leOfHom h) ≫ _ = _ ≫ 𝟙 R
        rw [Dmap_ι, Category.comp_id] }

lemma suppIn_Dobj (S : Finset (CPt X)) : SuppIn (Dobj R S) (ptsF S : Set X) := by
  intro V hV
  refine ⟨fun y y' ↦ injective_kernel_sec _ V ?_⟩
  have h0 : ∀ z : ToType ((Dobj R S).obj.obj (op V)), (kernel.ι (rhoS R S)).hom.app (op V) z = 0 :=
    fun z ↦ by
      have hz : (rhoS R S).hom.app (op V) ((kernel.ι (rhoS R S)).hom.app (op V) z) = 0 := by
        change ((kernel.ι (rhoS R S) ≫ rhoS R S).hom.app (op V)) z = 0
        rw [kernel.condition]
        exact TorsionColim.zero_hom_apply (op V) z
      have := (rhoS_eq_zero_iff R S V _).1 hz V (𝟙 V) hV
      rwa [op_id, CategoryTheory.Functor.map_id] at this
  rw [h0, h0]

lemma locallyKilled : TorsionColim.LocallyKilled (Dcocone R) := by
  intro S U _ y hy
  have hy0 : y = 0 := injective_kernel_sec _ U (hy.trans (map_zero _).symm)
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun V f _ ↦ ⟨S, 𝟙 S, ?_⟩⟩
  rw [hy0, map_zero, map_zero]

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

end WeilConjectures.TraceFormula.Finiteness


