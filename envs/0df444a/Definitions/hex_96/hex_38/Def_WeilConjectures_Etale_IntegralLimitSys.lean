-- Prove2me | Definitions.hex_96.hex_38.Def_WeilConjectures_Etale_IntegralLimitSys
-- name    : WeilConjectures_Etale_IntegralLimitSys
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:46.803455+00:00
-- url     : https://prove2.me/theorems/96384875-a1e6-5e48-ad9d-089735b93540
-- title:
--   $\operatorname{Spec}(B/J\otimes_BR)$ as a limit of finite stages, and locally constant sheaves on it
-- statement:
--   Let $B\to R$ be ring maps and $J$ an ideal of $B$ (universe $u$); for a finite set $s\subseteq R$ let $B[s]\subseteq R$ be the subalgebra it generates.
--   - `tRing`, `tCocone`, `isColimitTCocone`: $B/J\otimes_BR$ is the filtered colimit of the rings $B/J\otimes_BB[s]$.
--   - `tD`, `tCone`, `isLimitTCone`: dually $\operatorname{Spec}(B/J\otimes_BR)$ is the limit of the affine schemes $\operatorname{Spec}(B/J\otimes_BB[s])$, with maps `tg`, `tgc` to $\operatorname{Spec}B/J$ ($R$ integral over $B$ gives an integral morphism, instance).
--   - `pbD`, `pbC`, `isLimitPbC`, `pbm`, `pbc`: base change of this limit to an étale $\operatorname{Spec}B/J$-scheme $U$, again a limit (affine stages when $U$ is affine, instances).
--   - `KI` (finite subsets, directed and filtered; instances), `DS`, `CS`: for an abelian group $M$, the filtered diagram of pushforwards of locally constant $M$-valued functions from the stages, and its cocone to the pushforward from the limit; for $M$ finite it is a colimit (`isColimitCS`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a limit of quasi-compact quasi-separated schemes with affine transition maps, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_ed.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKilling
import Definitions.hex_4c.hex_06.Def_WeilConjectures_Etale_IntegralLimitPush
import Definitions.hex_9c.hex_fb.Def_WeilConjectures_Etale_LocallyConstantOnLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\operatorname{Spec}(B/J\otimes_BR)$ as a limit of finite stages, and locally constant sheaves on it -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.IntLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable (B : Type u) [CommRing B] (J : Ideal B) (R : Type u) [CommRing R] [Algebra B R]

/-- The transition map `B/J ⊗ B[s] → B/J ⊗ B[t]` for `s ⊆ t`. -/
abbrev tMap {s t : Finset R} (h : s ≤ t) :
    (B ⧸ J) ⊗[B] stg B s →ₐ[B] (B ⧸ J) ⊗[B] stg B t :=
  Algebra.TensorProduct.map (AlgHom.id B (B ⧸ J)) (Subalgebra.inclusion (stg_mono B h))

lemma tMap_tmul {s t : Finset R} (h : s ≤ t) (a : B ⧸ J) (x : stg B s) :
    tMap B J R h (a ⊗ₜ x) = a ⊗ₜ Subalgebra.inclusion (stg_mono B h) x := rfl

lemma tMap_id (s : Finset R) (z : (B ⧸ J) ⊗[B] stg B s) : tMap B J R (le_refl s) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a x => rfl
  | add x y hx hy => rw [map_add, hx, hy]

lemma tMap_comp {s t w : Finset R} (h : s ≤ t) (h' : t ≤ w) (z : (B ⧸ J) ⊗[B] stg B s) :
    tMap B J R h' (tMap B J R h z) = tMap B J R (h.trans h') z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rw [tMap_tmul, tMap_tmul, tMap_tmul, Subalgebra.inclusion_inclusion]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The diagram of rings `B/J ⊗_B B[s]` over finite subsets `s` of `R`. -/
def tRing : Finset R ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of ((B ⧸ J) ⊗[B] stg B s)
  map h := CommRingCat.ofHom (tMap B J R (leOfHom h)).toRingHom
  map_id s := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z ↦ tMap_id B J R s z
  map_comp h h' := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z ↦ (tMap_comp B J R (leOfHom h) (leOfHom h') z).symm

/-- The map from a stage to `B/J ⊗_B R`. -/
abbrev tVal (s : Finset R) : (B ⧸ J) ⊗[B] stg B s →ₐ[B] (B ⧸ J) ⊗[B] R :=
  Algebra.TensorProduct.map (AlgHom.id B (B ⧸ J)) (stg B s).val

lemma tVal_comp_tMap {s t : Finset R} (h : s ≤ t) :
    (tVal B J R t).comp (tMap B J R h) = tVal B J R s := by
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, Subalgebra.val_comp_inclusion]

lemma tVal_tMap {s t : Finset R} (h : s ≤ t) (z : (B ⧸ J) ⊗[B] stg B s) :
    tVal B J R t (tMap B J R h z) = tVal B J R s z :=
  AlgHom.congr_fun (tVal_comp_tMap B J R h) z

/-- The cocone of stages over `B/J ⊗_B R`. -/
def tCocone : Cocone (tRing B J R) where
  pt := CommRingCat.of ((B ⧸ J) ⊗[B] R)
  ι :=
    { app s := CommRingCat.ofHom (tVal B J R s).toRingHom
      naturality s t h := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun z ↦ tVal_tMap B J R (leOfHom h) z }

lemma mem_smul_top_of_tmul_eq_zero {r : R} (h : (1 : B ⧸ J) ⊗ₜ[B] r = 0) :
    r ∈ (J • ⊤ : Submodule B R) := by
  have h1 := congrArg (TensorProduct.quotTensorEquivQuotSMul R J) h
  rw [show (1 : B ⧸ J) = Ideal.Quotient.mk J 1 from (map_one _).symm,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).mp h1

lemma exists_stage_tmul_eq_zero {r : R} (hr : r ∈ (J • ⊤ : Submodule B R)) :
    ∃ s : Finset R, ∀ s' : Finset R, s ≤ s' → ∃ hm : r ∈ stg B s',
      (1 : B ⧸ J) ⊗ₜ[B] (⟨r, hm⟩ : stg B s') = 0 := by
  classical
  refine Submodule.smul_induction_on hr (fun j hj n _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · refine ⟨{n}, fun s' hs' ↦ ⟨Subalgebra.smul_mem _ (Algebra.subset_adjoin (hs'
      (Finset.mem_singleton_self n))) j, ?_⟩⟩
    have hn : n ∈ stg B s' := Algebra.subset_adjoin (hs' (Finset.mem_singleton_self n))
    have e : (⟨j • n, Subalgebra.smul_mem _ hn j⟩ : stg B s') = j • ⟨n, hn⟩ := rfl
    rw [e, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      show algebraMap B (B ⧸ J) j = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hj,
      TensorProduct.zero_tmul]
  · obtain ⟨s₁, h₁⟩ := hx
    obtain ⟨s₂, h₂⟩ := hy
    refine ⟨s₁ ∪ s₂, fun s' hs' ↦ ?_⟩
    obtain ⟨hm₁, e₁⟩ := h₁ s' (Finset.union_subset_left hs')
    obtain ⟨hm₂, e₂⟩ := h₂ s' (Finset.union_subset_right hs')
    refine ⟨Subalgebra.add_mem _ hm₁ hm₂, ?_⟩
    have e : (⟨x + y, Subalgebra.add_mem _ hm₁ hm₂⟩ : stg B s') = ⟨x, hm₁⟩ + ⟨y, hm₂⟩ := rfl
    rw [e, TensorProduct.tmul_add, e₁, e₂, add_zero]

/-- `B/J ⊗_B R` is the colimit of the stages. -/
def isColimitTCocone : IsColimit (tCocone B J R) := by
  classical
  refine isColimitOfRing _ (fun x ↦ ?_) (fun s y hy ↦ ?_)
  · obtain ⟨r, rfl⟩ := B7.surjective_includeRight B R J x
    refine ⟨{r}, (1 : B ⧸ J) ⊗ₜ ⟨r, Algebra.subset_adjoin (Finset.mem_coe.2
      (Finset.mem_singleton_self r))⟩, rfl⟩
  · obtain ⟨t, rfl⟩ := B7.surjective_includeRight B (stg B s) J y
    have h0 : (1 : B ⧸ J) ⊗ₜ[B] (t : R) = 0 := hy
    obtain ⟨s', hs'⟩ := exists_stage_tmul_eq_zero B J R (mem_smul_top_of_tmul_eq_zero B J R h0)
    obtain ⟨hm, e⟩ := hs' (s ∪ s') Finset.subset_union_right
    have hsu : s ≤ s ∪ s' := Finset.subset_union_left
    refine ⟨s ∪ s', homOfLE hsu, ?_⟩
    have ht : Subalgebra.inclusion (stg_mono B hsu) t = ⟨t, hm⟩ := Subtype.ext rfl
    change tMap B J R hsu ((1 : B ⧸ J) ⊗ₜ t) = 0
    rw [tMap_tmul, ht]
    exact e

/-- The cofiltered diagram of spectra of the stages. -/
abbrev tD : (Finset R)ᵒᵖ ⥤ Scheme.{u} := (tRing B J R).op ⋙ Scheme.Spec

/-- The cone `Spec (B/J ⊗_B R)` over the spectra of the stages. -/
abbrev tCone : Cone (tD B J R) := Scheme.Spec.mapCone (tCocone B J R).op

/-- `Spec (B/J ⊗_B R)` is the limit of the spectra of the stages. -/
def isLimitTCone : IsLimit (tCone B J R) :=
  isLimitOfPreserves Scheme.Spec (isColimitTCocone B J R).op

/-- The structure map from a stage to `Spec (B/J)`. -/
abbrev tg (i : (Finset R)ᵒᵖ) : (tD B J R).obj i ⟶ Torsor.SpecR (B ⧸ J) :=
  B7.wMap B J (stg B i.unop)

/-- The structure map `Spec (B/J ⊗_B R) → Spec (B/J)`. -/
abbrev tgc : (tCone B J R).pt ⟶ Torsor.SpecR (B ⧸ J) := B7.wMap B J R

lemma tg_w {i j : (Finset R)ᵒᵖ} (a : i ⟶ j) : (tD B J R).map a ≫ tg B J R j = tg B J R i := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1

lemma tgc_w (i : (Finset R)ᵒᵖ) : (tCone B J R).π.app i ≫ tg B J R i = tgc B J R := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1

/-- Each stage is affine. Registered as an instance. -/
instance instIsAffineObjOppositeFinsetSchemeTD (i : (Finset R)ᵒᵖ) : IsAffine ((tD B J R).obj i) :=
  inferInstanceAs (IsAffine (Spec _))

/-- For `R` integral over `B`, the structure map is integral. Registered as an instance. -/
instance isIntegralHom_tgc [Algebra.IsIntegral B R] : IsIntegralHom (tgc B J R) := by
  change IsIntegralHom (Spec.map _)
  rw [IsIntegralHom.SpecMap_iff]
  exact fun x ↦ (Algebra.IsIntegral.tensorProduct B (B ⧸ J) R).isIntegral x

section PB

variable {B J R}
variable (U : (Torsor.SpecR (B ⧸ J)).Etale)

variable (R) in

/-- The base change of the stages to an étale object `U`. -/
abbrev pbD : (Finset R)ᵒᵖ ⥤ Scheme.{u} :=
  pbDiagram U.hom (tD B J R) (tg B J R) (tg_w B J R)

variable (R) in

/-- The base change of the limit cone to `U`. -/
abbrev pbC : Cone (pbD R U) :=
  pbCone U.hom (tD B J R) (tg B J R) (tg_w B J R) (tgc B J R) (tgc_w B J R)

/-- The index category of finite subsets is connected. Registered as an instance. -/
instance instIsConnectedOppositeFinset : IsConnected (Finset R)ᵒᵖ := IsCofiltered.isConnected _

variable (R) in

/-- The base change to `U` of the limit is a limit. -/
def isLimitPbC : IsLimit (pbC R U) := isLimitPbCone U.hom _ _ (isLimitTCone B J R)

/-- Base changes of the stages to an affine `U` are affine. Registered as an instance. -/
instance isAffine_pbD [IsAffine U.left] (i : (Finset R)ᵒᵖ) : IsAffine ((pbD R U).obj i) := by
  change IsAffine (pullback U.hom (tg B J R i))
  have : IsAffineHom (tg B J R i) := isAffineHom_of_isAffine _
  have : IsAffineHom (pullback.fst U.hom (tg B J R i)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine ((𝟭 Scheme).obj U.left) := ‹IsAffine U.left›
  exact isAffine_of_isAffineHom (pullback.fst U.hom (tg B J R i))

/-- Transition maps of the base-changed stages. -/
abbrev pbm {i j : (Finset R)ᵒᵖ} (a : i ⟶ j) :
    pullback U.hom (tg B J R i) ⟶ pullback U.hom (tg B J R j) := (pbD R U).map a

/-- Projection from the base-changed limit to a base-changed stage. -/
abbrev pbc (i : (Finset R)ᵒᵖ) : pullback U.hom (tgc B J R) ⟶ pullback U.hom (tg B J R i) :=
  pbConeπ U.hom (tD B J R) (tg B J R) (tgc B J R) (tgc_w B J R) i

lemma pbm_id (i : (Finset R)ᵒᵖ) : pbm U (𝟙 i) = 𝟙 _ := (pbD R U).map_id i

lemma pbm_comp {i j k : (Finset R)ᵒᵖ} (a : i ⟶ j) (b : j ⟶ k) :
    pbm U (a ≫ b) = pbm U a ≫ pbm U b := (pbD R U).map_comp a b

/-- Base-changed stages over an affine `U` are quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatObjOppositeFinsetSchemePbDOfIsAffineLeftDiscretePUnit [IsAffine U.left] (i : (Finset R)ᵒᵖ) : CompactSpace ((pbD R U).obj i) := inferInstance

/-- Base-changed stages over an affine `U` are quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeFinsetSchemePbDOfIsAffineLeftDiscretePUnit [IsAffine U.left] (i : (Finset R)ᵒᵖ) : QuasiSeparatedSpace ((pbD R U).obj i) :=
  inferInstance

/-- Transition maps of base-changed stages are affine. Registered as an instance. -/
instance instIsAffineHomMapOppositeFinsetSchemePbDOfIsAffineLeftDiscretePUnit [IsAffine U.left] {i j : (Finset R)ᵒᵖ} (a : i ⟶ j) : IsAffineHom ((pbD R U).map a) :=
  isAffineHom_of_isAffine _

variable {U}

lemma pbm_bc {V : (Torsor.SpecR (B ⧸ J)).Etale} (f : V ⟶ U) {i j : (Finset R)ᵒᵖ} (a : i ⟶ j) :
    ((smallEtaleBaseChange (tg B J R i)).map f).left ≫ pbm U a =
      pbm V a ≫ ((smallEtaleBaseChange (tg B J R j)).map f).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, pbDiagram_map_fst, ProLim.bc_map_fst, Category.assoc, ProLim.bc_map_fst,
      ← Category.assoc, pbDiagram_map_fst]
  · rw [Category.assoc, pbDiagram_map_snd, ← Category.assoc, ProLim.bc_map_snd, Category.assoc,
      ProLim.bc_map_snd, pbDiagram_map_snd]

lemma pbc_bc {V : (Torsor.SpecR (B ⧸ J)).Etale} (f : V ⟶ U) (i : (Finset R)ᵒᵖ) :
    ((smallEtaleBaseChange (tgc B J R)).map f).left ≫ pbc U i =
      pbc V i ≫ ((smallEtaleBaseChange (tg B J R i)).map f).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, pbConeπ_fst, ProLim.bc_map_fst, Category.assoc, ProLim.bc_map_fst,
      ← Category.assoc, pbConeπ_fst]
  · rw [Category.assoc, pbConeπ_snd, ← Category.assoc, ProLim.bc_map_snd, Category.assoc,
      ProLim.bc_map_snd, pbConeπ_snd]

end PB

section Sheaves

variable (M : Ab.{u + 1})

/-- Finite subsets of `R`, lifted to universe `u + 1`, as a directed index. -/
abbrev KI : Type (u + 1) := ULift.{u + 1} (Finset R)

/-- The finite subsets are directed. Registered as an instance. -/
instance instIsDirectedKILe : IsDirected (KI R) (· ≤ ·) := by
  classical
  exact ⟨fun a b ↦ ⟨⟨a.down ⊔ b.down⟩, (le_sup_left : a.down ≤ _), (le_sup_right : b.down ≤ _)⟩⟩

/-- The index of finite subsets is nonempty. Registered as an instance. -/
instance instNonemptyKI : Nonempty (KI R) := ⟨⟨∅⟩⟩

/-- The index of finite subsets is filtered. Registered as an instance. -/
instance instIsFilteredKI : IsFiltered (KI R) := isFiltered_of_directed_le_nonempty _

/-- A finite subset as an object of the opposite index category. -/
abbrev ix (k : KI R) : (Finset R)ᵒᵖ := op k.down

/-- The opposite morphism of an inclusion of finite subsets. -/
abbrev ixHom {k k' : KI R} (f : k ⟶ k') : ix R k' ⟶ ix R k :=
  (homOfLE (show k.down ≤ k'.down from (leOfHom f : k ≤ k'))).op

/-- The pushforward of locally constant `M`-valued functions from a stage. -/
abbrev DSobj (k : KI R) : SmallEtaleAbelianSheaf (Torsor.SpecR (B ⧸ J)) :=
  (smallEtalePushforward (tg B J R (ix R k))).obj (LocConstU.LC (X := (tD B J R).obj (ix R k)) M)

/-- The transition maps of the diagram `DS`. -/
def DSmap {k k' : KI R} (f : k ⟶ k') : DSobj B J R M k ⟶ DSobj B J R M k' :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (pbm U.unop (ixHom R f)).base.hom)
      naturality U V g := by
        ext s
        apply LocallyConstant.ext
        intro x
        have := congrArg (fun φ ↦ φ.base x) (pbm_bc g.unop (ixHom R f))
        let s' : LocallyConstant ↥(pullback U.unop.hom (tg B J R (ix R k)) : Scheme.{u}) M := s
        exact congrArg s' this.symm }

lemma DSmap_apply {k k' : KI R} (f : k ⟶ k') (U : (Torsor.SpecR (B ⧸ J)).Etale)
    (s : LocallyConstant ↥(pullback U.hom (tg B J R (ix R k)) : Scheme.{u}) M) :
    (DSmap B J R M f).hom.app (op U) s = s.comap (pbm U (ixHom R f)).base.hom := rfl

/-- The filtered diagram of pushforwards of locally constant functions from the stages. -/
def DS : KI R ⥤ SmallEtaleAbelianSheaf (Torsor.SpecR (B ⧸ J)) where
  obj := DSobj B J R M
  map := DSmap B J R M
  map_id k := by
    apply Sheaf.hom_ext
    ext U s
    apply LocallyConstant.ext
    intro x
    let s' : LocallyConstant ↥(pullback U.unop.hom (tg B J R (ix R k)) : Scheme.{u}) M := s
    change s' ((pbm U.unop (ixHom R (𝟙 k))) x) = s' x
    rw [show ixHom R (𝟙 k) = 𝟙 _ from Subsingleton.elim _ _, pbm_id]
    rfl
  map_comp f g := by
    apply Sheaf.hom_ext
    ext U s
    apply LocallyConstant.ext
    intro x
    let s' : LocallyConstant ↥(pullback U.unop.hom (tg B J R (ix R _)) : Scheme.{u}) M := s
    change s' ((pbm U.unop (ixHom R (f ≫ g))) x) =
      s' ((pbm U.unop (ixHom R f)) ((pbm U.unop (ixHom R g)) x))
    rw [show ixHom R (f ≫ g) = ixHom R g ≫ ixHom R f from Subsingleton.elim _ _, pbm_comp]
    rfl

/-- The pushforward of locally constant `M`-valued functions from the limit. -/
abbrev CSpt : SmallEtaleAbelianSheaf (Torsor.SpecR (B ⧸ J)) :=
  (smallEtalePushforward (tgc B J R)).obj (LocConstU.LC (X := (tCone B J R).pt) M)

/-- The map from a stage of `DS` to the pushforward from the limit. -/
def CSι (k : KI R) : DSobj B J R M k ⟶ CSpt B J R M :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (pbc U.unop (ix R k)).base.hom)
      naturality U V g := by
        ext s
        apply LocallyConstant.ext
        intro x
        have := congrArg (fun φ ↦ φ.base x) (pbc_bc g.unop (ix R k))
        let s' : LocallyConstant ↥(pullback U.unop.hom (tg B J R (ix R k)) : Scheme.{u}) M := s
        exact congrArg s' this.symm }

/-- The cocone of `DS` with vertex the pushforward from the limit. -/
def CS : Cocone (DS B J R M) where
  pt := CSpt B J R M
  ι :=
    { app := CSι B J R M
      naturality k k' f := by
        apply Sheaf.hom_ext
        ext U s
        apply LocallyConstant.ext
        intro x
        let s' : LocallyConstant ↥(pullback U.unop.hom (tg B J R (ix R k)) : Scheme.{u}) M := s
        change s' ((pbm U.unop (ixHom R f)) ((pbc U.unop (ix R k')) x)) = s' ((pbc U.unop (ix R k)) x)
        rw [← Scheme.Hom.comp_apply, pbConeπ_comp_map] }

variable [Finite (ToType M)]

lemma CS_locallyKilled : TorsionColim.LocallyKilled (CS B J R M) := by
  intro k U hU y hy
  have hy' : y.comap (pbc U (ix R k)).base.hom = 0 := hy
  obtain ⟨j, a, ha⟩ := exists_lc_eq_zero (pbD R U) (isLimitPbC R U) y hy'
  refine ⟨⊤, (Scheme.smallEtaleTopology _).top_mem _, fun V f _ ↦ ?_⟩
  let k' : KI R := ⟨j.unop⟩
  let g : k ⟶ k' := homOfLE (show k.down ≤ j.unop from leOfHom a.unop)
  have e : (DSmap B J R M g).hom.app (op U) y = 0 := by
    rw [DSmap_apply, show ixHom R g = a from Subsingleton.elim _ _]
    exact ha
  refine ⟨k', g, ?_⟩
  have hn := ConcreteCategory.congr_hom ((DSmap B J R M g).hom.naturality f.op) y
  simp only [ConcreteCategory.comp_apply] at hn
  change (DSmap B J R M g).hom.app (op V) ((DSobj B J R M k).obj.map f.op y) = 0
  rw [hn, e, map_zero]

lemma CS_locallyGenerated : TorsionColim.LocallyGenerated (CS B J R M) := by
  intro U s
  let P : Presieve U := fun V f ↦ ∃ (W : (Torsor.SpecR (B ⧸ J)).Etale) (_ : IsAffine W.left)
    (a : W ⟶ U) (b : V ⟶ W), b ≫ a = f
  have hP : ∀ {V V' : (Torsor.SpecR (B ⧸ J)).Etale} {f : V ⟶ U}, P f → ∀ g : V' ⟶ V, P (g ≫ f) := by
    rintro V V' f ⟨W, hW, a, b, rfl⟩ g
    exact ⟨W, hW, a, g ≫ b, Category.assoc _ _ _⟩
  let S : Sieve U := { arrows := P, downward_closed := hP }
  refine ⟨S, TorsionColim.mem_of_affine S fun W a hW ↦ ?_, ?_⟩
  · rw [Sieve.pullback_eq_top_of_mem _ (show P a from ⟨W, hW, a, 𝟙 _, Category.id_comp _⟩)]
    exact (Scheme.smallEtaleTopology _).top_mem _
  · rintro V f ⟨W, hW, a, b, rfl⟩
    let sW : LocallyConstant ↥(pullback W.hom (tgc B J R) : Scheme.{u}) M := (CSpt B J R M).obj.map a.op s
    obtain ⟨i, g, hg⟩ := exists_lc_desc (pbD R W) (isLimitPbC R W) sW
    let k : KI R := ULift.up i.unop
    let g' : ToType ((DSobj B J R M k).obj.obj (op W)) := g
    have e : (CSι B J R M k).hom.app (op W) g' = sW := hg
    have hn := ConcreteCategory.congr_hom ((CSι B J R M k).hom.naturality b.op) g'
    simp only [ConcreteCategory.comp_apply] at hn
    refine ⟨k, (DSobj B J R M k).obj.map b.op g', hn.trans ?_⟩
    rw [e, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rfl

/-- For finite `M`, the cocone `CS` is a colimit. -/
def isColimitCS : IsColimit (CS B J R M) :=
  (TorsionColim.isColimit_of_local (CS_locallyGenerated B J R M) (CS_locallyKilled B J R M)).some

omit [Finite (ToType M)] in
lemma lcRestr_comp_CSι (k : KI R) :
    HenselPair.lcRestr (tg B J R (ix R k)) M ≫ CSι B J R M k = HenselPair.lcRestr (tgc B J R) M := by
  apply Sheaf.hom_ext
  ext U s
  apply LocallyConstant.ext
  intro x
  let s' : LocallyConstant ↥U.unop.left M := s
  change s' ((pullback.fst U.unop.hom (tg B J R (ix R k))) ((pbc U.unop (ix R k)) x)) =
    s' ((pullback.fst U.unop.hom (tgc B J R)) x)
  rw [← Scheme.Hom.comp_apply, pbConeπ_fst]

omit [Finite (ToType M)] in
lemma lcRestr_comp_DSmap {k k' : KI R} (f : k ⟶ k') :
    HenselPair.lcRestr (tg B J R (ix R k)) M ≫ (DS B J R M).map f =
      HenselPair.lcRestr (tg B J R (ix R k')) M := by
  apply Sheaf.hom_ext
  ext U s
  apply LocallyConstant.ext
  intro x
  let s' : LocallyConstant ↥U.unop.left M := s
  change s' ((pullback.fst U.unop.hom (tg B J R (ix R k))) ((pbm U.unop (ixHom R f)) x)) =
    s' ((pullback.fst U.unop.hom (tg B J R (ix R k'))) x)
  rw [← Scheme.Hom.comp_apply, pbDiagram_map_fst]

end Sheaves

end WeilConjectures.Etale.IntLim


