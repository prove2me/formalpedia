-- Prove2me | solution 1 for SP4Homology.isZero_H_one_of_simplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T03:24:11.433419+00:00
-- url     : https://prove2.me/submissions/bde54709-6f4d-4280-8719-285b9f1e69fd

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_f0.hex_6e.Def_SP4Homology

set_option autoImplicit false

open CategoryTheory Limits Opposite AlgebraicTopology

namespace SimplyConnectedH1Zero

/-! ### Concrete singular chain complex `GChains X` -/

noncomputable abbrev Chains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

noncomputable abbrev FChains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
    (TopCat.toSSet.obj (TopCat.of X) ⋙ ModuleCat.free ℤ)

noncomputable def coyonedaIsoForget :
    coyoneda.obj (op (ModuleCat.of ℤ ℤ)) ≅ forget (ModuleCat.{0} ℤ) :=
  NatIso.ofComponents
    (fun M => Equiv.toIso
      { toFun := fun f => f.hom (1 : ℤ)
        invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m)
        left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (by simp; exact @one_smul ℤ M _ M.isModule.toMulAction _))
        right_inv := fun m => by simp; exact @one_smul ℤ M _ M.isModule.toMulAction _ })
    (fun _ => by ext; rfl)

noncomputable def sigmaConstIsoFree :
    sigmaConst.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.free ℤ :=
  (sigmaConstAdj (ModuleCat.of ℤ ℤ)).leftAdjointUniq
    ((ModuleCat.adj ℤ).ofNatIsoRight coyonedaIsoForget.symm)

noncomputable def chainsIso (X : Type) [TopologicalSpace X] : Chains X ≅ FChains X :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso
    (Functor.isoWhiskerLeft (TopCat.toSSet.obj (TopCat.of X)) sigmaConstIsoFree)

abbrev Smp (n : ℕ) : Type := ↥(stdSimplex ℝ (Fin (n + 1)))

noncomputable def faceMap {k l : ℕ} (g : Fin (k + 1) → Fin (l + 1)) : C(Smp k, Smp l) :=
  ⟨stdSimplex.map g, stdSimplex.continuous_map g⟩

lemma faceMap_id (k : ℕ) : faceMap (id : Fin (k + 1) → Fin (k + 1)) = ContinuousMap.id _ := by
  ext x : 1
  exact stdSimplex.map_id_apply x

lemma faceMap_comp {k l m : ℕ} (g : Fin (k + 1) → Fin (l + 1)) (h : Fin (l + 1) → Fin (m + 1)) :
    (faceMap h).comp (faceMap g) = faceMap (h ∘ g) := by
  ext x : 1
  exact stdSimplex.map_comp_apply g h x

noncomputable def singSSet (X : Type) [TopologicalSpace X] : SSet.{0} where
  obj k := C(Smp k.unop.len, X)
  map f := ↾(fun φ => φ.comp (faceMap f.unop.toOrderHom))
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change φ.comp (faceMap id) = φ
    rw [faceMap_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change φ.comp (faceMap (g.unop ≫ f.unop).toOrderHom) =
      (φ.comp (faceMap f.unop.toOrderHom)).comp (faceMap g.unop.toOrderHom)
    rw [ContinuousMap.comp_assoc, faceMap_comp]
    rfl

noncomputable def singIso (X : Type) [TopologicalSpace X] :
    TopCat.toSSet.obj (TopCat.of X) ≅ singSSet X :=
  NatIso.ofComponents (fun k => Equiv.toIso ((TopCat.of X).toSSetObjEquiv k)) (fun _ => rfl)

noncomputable abbrev GChains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (singSSet X ⋙ ModuleCat.free ℤ)

noncomputable def fgIso (X : Type) [TopologicalSpace X] : FChains X ≅ GChains X :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso
    (Functor.isoWhiskerRight (singIso X) (ModuleCat.free ℤ))

noncomputable def cgIso (X : Type) [TopologicalSpace X] : Chains X ≅ GChains X :=
  chainsIso X ≪≫ fgIso X

abbrev Ch (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  C(Smp k, X) →₀ ℤ

noncomputable abbrev bd (X : Type) [TopologicalSpace X] (k : ℕ) : Ch (k + 1) X →ₗ[ℤ] Ch k X :=
  ((GChains X).d (k + 1) k).hom

lemma bd_single {X : Type} [TopologicalSpace X] (k : ℕ) (η : C(Smp (k + 1), X)) (r : ℤ) :
    bd X k (Finsupp.single η r) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (η.comp (faceMap i.succAbove)) r := by
  have hd : bd X k =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain ℤ ℤ (fun τ : C(Smp (k + 1), X) => τ.comp (faceMap i.succAbove)) := by
    rw [bd, show (GChains X).d (k + 1) k = _ from AlternatingFaceMapComplex.obj_d_eq _ k]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  rw [hd, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-! ### Homeomorphism between `unitInterval` and `Smp 1` -/

def fromUnit (t : unitInterval) : Smp 1 :=
  ⟨![1 - (t : ℝ), (t : ℝ)],
    ⟨fun i => by
      fin_cases i
      · dsimp; linarith [t.2.2]
      · dsimp; exact t.2.1,
     by simp [Fin.sum_univ_two]⟩⟩

lemma continuous_fromUnit : Continuous fromUnit := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · dsimp; exact continuous_const.sub continuous_subtype_val
  · dsimp; exact continuous_subtype_val

@[simp] lemma fromUnit_apply_zero (t : unitInterval) : (fromUnit t) 0 = 1 - (t : ℝ) := rfl
@[simp] lemma fromUnit_apply_one (t : unitInterval) : (fromUnit t) 1 = (t : ℝ) := rfl

lemma fromUnit_zero : fromUnit 0 = stdSimplex.vertex (0 : Fin 2) := by
  apply stdSimplex.ext
  funext i
  fin_cases i <;> simp [stdSimplex.vertex]

lemma fromUnit_one : fromUnit 1 = stdSimplex.vertex (1 : Fin 2) := by
  apply stdSimplex.ext
  funext i
  fin_cases i <;> simp [stdSimplex.vertex]

def toUnit (u : Smp 1) : unitInterval :=
  ⟨u 1, stdSimplex.zero_le u 1, stdSimplex.le_one u 1⟩

lemma continuous_toUnit : Continuous toUnit :=
  Continuous.subtype_mk ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _

lemma fromUnit_toUnit (u : Smp 1) : fromUnit (toUnit u) = u := by
  apply stdSimplex.ext
  funext i
  have hsum := stdSimplex.sum_eq_one u
  rw [Fin.sum_univ_two] at hsum
  fin_cases i
  · change 1 - u 1 = u 0; linarith
  · rfl

lemma toUnit_fromUnit (t : unitInterval) : toUnit (fromUnit t) = t := by
  ext
  rfl

def segOfPath {X : Type} [TopologicalSpace X] {a b : X} (γ : Path a b) : C(Smp 1, X) :=
  ⟨fun u => γ (toUnit u), γ.continuous.comp continuous_toUnit⟩

def pathOfSimplex {X : Type} [TopologicalSpace X] (η : C(Smp 1, X)) :
    Path (η (stdSimplex.vertex 0)) (η (stdSimplex.vertex 1)) where
  toFun t := η (fromUnit t)
  continuous_toFun := η.continuous.comp continuous_fromUnit
  source' := congrArg η fromUnit_zero
  target' := congrArg η fromUnit_one

lemma segOfPath_pathOfSimplex {X : Type} [TopologicalSpace X] (η : C(Smp 1, X)) :
    segOfPath (pathOfSimplex η) = η :=
  ContinuousMap.ext fun u => congrArg η (fromUnit_toUnit u)

/-! ### Filling a path homotopy with a singular `2`-simplex -/

noncomputable def uCoord (w : Smp 2) : unitInterval :=
  ⟨w 1 / 2 + w 2,
    by
      have h1 := stdSimplex.zero_le w 1
      have h2 := stdSimplex.zero_le w 2
      linarith,
    by
      have h0 := stdSimplex.zero_le w 0
      have h1 := stdSimplex.zero_le w 1
      have hsum := stdSimplex.sum_eq_one w
      rw [Fin.sum_univ_three] at hsum
      linarith⟩

lemma continuous_uCoord : Continuous uCoord := by
  refine Continuous.subtype_mk ?_ _
  have c1 : Continuous fun w : Smp 2 => w 1 := (continuous_apply 1).comp continuous_subtype_val
  have c2 : Continuous fun w : Smp 2 => w 2 := (continuous_apply 2).comp continuous_subtype_val
  exact (c1.div_const 2).add c2

noncomputable def mVal (w : Smp 2) : ℝ :=
  2 * min (w 0) (w 2)

noncomputable def dVal (w : Smp 2) : ℝ :=
  w 1 + mVal w

lemma continuous_mVal : Continuous mVal := by
  have c0 : Continuous fun w : Smp 2 => w 0 := (continuous_apply 0).comp continuous_subtype_val
  have c2 : Continuous fun w : Smp 2 => w 2 := (continuous_apply 2).comp continuous_subtype_val
  exact continuous_const.mul (c0.min c2)

lemma continuous_dVal : Continuous dVal :=
  ((continuous_apply 1).comp continuous_subtype_val).add continuous_mVal

lemma mVal_nonneg (w : Smp 2) : 0 ≤ mVal w := by
  have h0 := stdSimplex.zero_le w 0
  have h2 := stdSimplex.zero_le w 2
  have hm : 0 ≤ min (w 0) (w 2) := le_min h0 h2
  dsimp [mVal]
  linarith

lemma mVal_le_dVal (w : Smp 2) : mVal w ≤ dVal w := by
  have h1 := stdSimplex.zero_le w 1
  dsimp [dVal]
  linarith

noncomputable def sCoord (w : Smp 2) : unitInterval :=
  if hd : dVal w = 0 then 0
  else
    ⟨mVal w / dVal w,
      div_nonneg (mVal_nonneg w)
        (lt_of_le_of_ne (le_trans (mVal_nonneg w) (mVal_le_dVal w)) (Ne.symm hd)).le,
      (div_le_one (lt_of_le_of_ne (le_trans (mVal_nonneg w) (mVal_le_dVal w)) (Ne.symm hd))).mpr
        (mVal_le_dVal w)⟩

lemma dVal_eq_zero_iff (w : Smp 2) :
    dVal w = 0 ↔ uCoord w = 0 ∨ uCoord w = 1 := by
  have h0 := stdSimplex.zero_le w 0
  have h1 := stdSimplex.zero_le w 1
  have h2 := stdSimplex.zero_le w 2
  have hm := mVal_nonneg w
  have hsum := stdSimplex.sum_eq_one w
  rw [Fin.sum_univ_three] at hsum
  constructor
  · intro hd
    have hw1 : w 1 = 0 := by dsimp [dVal] at hd; linarith
    have hm0 : mVal w = 0 := by dsimp [dVal] at hd; linarith
    have hmin : min (w 0) (w 2) = 0 := by dsimp [mVal] at hm0; linarith
    rcases min_cases (w 0) (w 2) with ⟨h0eq, _⟩ | ⟨h2eq, _⟩
    · right; ext; dsimp [uCoord]; linarith
    · left; ext; dsimp [uCoord]; linarith
  · rintro (hu0 | hu1)
    · have hu0' : w 1 / 2 + w 2 = 0 := congrArg Subtype.val hu0
      have hw1 : w 1 = 0 := by linarith
      have hw2 : w 2 = 0 := by linarith
      dsimp [dVal, mVal]
      rw [hw1, hw2, min_eq_right h0]
      ring
    · have hu1' : w 1 / 2 + w 2 = 1 := congrArg Subtype.val hu1
      have hw1 : w 1 = 0 := by linarith
      have hw0 : w 0 = 0 := by linarith
      dsimp [dVal, mVal]
      rw [hw1, hw0, min_eq_left h2]
      ring

lemma continuousAt_sCoord_of_dVal_ne_zero {w : Smp 2} (hd : dVal w ≠ 0) :
    ContinuousAt sCoord w := by
  have hopen : IsOpen (dVal ⁻¹' ({(0 : ℝ)}ᶜ)) := isOpen_compl_singleton.preimage continuous_dVal
  have hnhds : dVal ⁻¹' ({(0 : ℝ)}ᶜ) ∈ nhds w := hopen.mem_nhds hd
  have hdiv : ContinuousAt (fun w' : Smp 2 => mVal w' / dVal w') w :=
    continuous_mVal.continuousAt.div continuous_dVal.continuousAt hd
  have hsw : (sCoord w : ℝ) = mVal w / dVal w := by
    unfold sCoord; rw [dif_neg hd]
  have hsub : ContinuousAt (fun w' : Smp 2 => (sCoord w' : ℝ)) w := by
    rw [ContinuousAt, hsw]
    refine Filter.Tendsto.congr' ?_ hdiv
    filter_upwards [hnhds] with w' hw'
    have hw'' : dVal w' ≠ 0 := hw'
    unfold sCoord
    rw [dif_neg hw'']
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hsub

lemma continuous_fillMap {X : Type} [TopologicalSpace X] {x₀ x₁ : X} {p₀ p₁ : Path x₀ x₁}
    (F : Path.Homotopy p₀ p₁) :
    Continuous (fun w : Smp 2 => F (sCoord w, uCoord w)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hd : dVal w = 0
  · rcases (dVal_eq_zero_iff w).mp hd with hu0 | hu1
    · rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      have hval : F (sCoord w, uCoord w) = x₀ := by rw [hu0]; exact F.source _
      rw [hval] at hU
      obtain ⟨O, hOU, hOopen, hxO⟩ := mem_nhds_iff.mp hU
      have hsub : (Set.univ : Set unitInterval) ×ˢ ({(0 : unitInterval)} : Set unitInterval) ⊆
          F ⁻¹' O := by
        rintro ⟨s, u⟩ ⟨-, hu⟩
        rw [Set.mem_singleton_iff] at hu
        subst hu
        simpa [F.source s] using hxO
      obtain ⟨W, V, -, hVopen, hWuniv, h0V, hprod⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton
          (hOopen.preimage F.continuous) hsub
      have h0mem : (0 : unitInterval) ∈ V := h0V (Set.mem_singleton (0 : unitInterval))
      have hwV : uCoord ⁻¹' V ∈ nhds w :=
        (hVopen.preimage continuous_uCoord).mem_nhds (by simpa [hu0] using h0mem)
      exact Filter.mem_of_superset hwV fun w' hw' =>
        hOU (hprod ⟨hWuniv (Set.mem_univ (sCoord w')), hw'⟩)
    · rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      have hval : F (sCoord w, uCoord w) = x₁ := by rw [hu1]; exact F.target _
      rw [hval] at hU
      obtain ⟨O, hOU, hOopen, hxO⟩ := mem_nhds_iff.mp hU
      have hsub : (Set.univ : Set unitInterval) ×ˢ ({(1 : unitInterval)} : Set unitInterval) ⊆
          F ⁻¹' O := by
        rintro ⟨s, u⟩ ⟨-, hu⟩
        rw [Set.mem_singleton_iff] at hu
        subst hu
        simpa [F.target s] using hxO
      obtain ⟨W, V, -, hVopen, hWuniv, h1V, hprod⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton
          (hOopen.preimage F.continuous) hsub
      have h1mem : (1 : unitInterval) ∈ V := h1V (Set.mem_singleton (1 : unitInterval))
      have hwV : uCoord ⁻¹' V ∈ nhds w :=
        (hVopen.preimage continuous_uCoord).mem_nhds (by simpa [hu1] using h1mem)
      exact Filter.mem_of_superset hwV fun w' hw' =>
        hOU (hprod ⟨hWuniv (Set.mem_univ (sCoord w')), hw'⟩)
  · exact F.continuous.continuousAt.comp
      ((continuousAt_sCoord_of_dVal_ne_zero hd).prodMk continuous_uCoord.continuousAt)

noncomputable def fillHomotopy {X : Type} [TopologicalSpace X] {p₀ a b : X}
    (γa : Path p₀ a) (p : Path a b) (γb : Path p₀ b)
    (F : Path.Homotopy (γa.trans p) γb) : C(Smp 2, X) :=
  ⟨fun w => F (sCoord w, uCoord w), continuous_fillMap F⟩

/-! ### Face computations for `fillHomotopy` -/

lemma face0_fromUnit (t : unitInterval) :
    (faceMap (0 : Fin 3).succAbove (fromUnit t) : Fin 3 → ℝ) = ![0, 1 - (t : ℝ), (t : ℝ)] := by
  funext j
  simp only [faceMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

lemma face1_fromUnit (t : unitInterval) :
    (faceMap (1 : Fin 3).succAbove (fromUnit t) : Fin 3 → ℝ) = ![1 - (t : ℝ), 0, (t : ℝ)] := by
  funext j
  simp only [faceMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

lemma face2_fromUnit (t : unitInterval) :
    (faceMap (2 : Fin 3).succAbove (fromUnit t) : Fin 3 → ℝ) = ![1 - (t : ℝ), (t : ℝ), 0] := by
  funext j
  simp only [faceMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

lemma fillHomotopy_face0 {X : Type} [TopologicalSpace X] {p₀ a b : X}
    (γa : Path p₀ a) (p : Path a b) (γb : Path p₀ b)
    (F : Path.Homotopy (γa.trans p) γb) :
    (fillHomotopy γa p γb F).comp (faceMap (0 : Fin 3).succAbove) = segOfPath p := by
  ext u
  rw [← fromUnit_toUnit u]
  set t := toUnit u
  set w := faceMap (0 : Fin 3).succAbove (fromUnit t)
  have hcoo : (w : Fin 3 → ℝ) = ![0, 1 - (t : ℝ), (t : ℝ)] := face0_fromUnit t
  have hw0 : w 0 = 0 := congrFun hcoo 0
  have hw1 : w 1 = 1 - (t : ℝ) := congrFun hcoo 1
  have hw2 : w 2 = (t : ℝ) := congrFun hcoo 2
  have hs : sCoord w = 0 := by
    unfold sCoord
    split_ifs with hd
    · rfl
    · ext
      have hm : mVal w = 0 := by
        unfold mVal
        rw [hw0, min_eq_left (by rw [hw2]; exact t.2.1)]
        ring
      change mVal w / dVal w = 0
      rw [hm, zero_div]
  have hu : (uCoord w : ℝ) = (1 + (t : ℝ)) / 2 := by
    unfold uCoord
    dsimp
    rw [hw1, hw2]
    ring
  change F (sCoord w, uCoord w) = p (toUnit (fromUnit t))
  rw [hs, toUnit_fromUnit, F.apply_zero]
  change (γa.trans p) (uCoord w) = p t
  rw [Path.trans_apply]
  split_ifs with hle
  · have ht0 : (t : ℝ) = 0 := by linarith [t.2.1]
    have ht_zero : t = 0 := Subtype.ext ht0
    trans (γa 1)
    · congr 1; ext; dsimp; linarith
    · rw [ht_zero, γa.target, p.source]
  · congr 1
    ext
    dsimp
    linarith

lemma fillHomotopy_face2 {X : Type} [TopologicalSpace X] {p₀ a b : X}
    (γa : Path p₀ a) (p : Path a b) (γb : Path p₀ b)
    (F : Path.Homotopy (γa.trans p) γb) :
    (fillHomotopy γa p γb F).comp (faceMap (2 : Fin 3).succAbove) = segOfPath γa := by
  ext u
  rw [← fromUnit_toUnit u]
  set t := toUnit u
  set w := faceMap (2 : Fin 3).succAbove (fromUnit t)
  have hcoo : (w : Fin 3 → ℝ) = ![1 - (t : ℝ), (t : ℝ), 0] := face2_fromUnit t
  have hw0 : w 0 = 1 - (t : ℝ) := congrFun hcoo 0
  have hw1 : w 1 = (t : ℝ) := congrFun hcoo 1
  have hw2 : w 2 = 0 := congrFun hcoo 2
  have hs : sCoord w = 0 := by
    unfold sCoord
    split_ifs with hd
    · rfl
    · ext
      have hm : mVal w = 0 := by
        unfold mVal
        rw [hw2, min_eq_right (by rw [hw0]; linarith [t.2.2])]
        ring
      change mVal w / dVal w = 0
      rw [hm, zero_div]
  have hu : (uCoord w : ℝ) = (t : ℝ) / 2 := by
    unfold uCoord
    dsimp
    rw [hw1, hw2]
    ring
  change F (sCoord w, uCoord w) = γa (toUnit (fromUnit t))
  rw [hs, toUnit_fromUnit, F.apply_zero]
  change (γa.trans p) (uCoord w) = γa t
  rw [Path.trans_apply]
  have hle : (uCoord w : ℝ) ≤ 1 / 2 := by linarith [t.2.2]
  rw [dif_pos hle]
  congr 1
  ext
  dsimp
  linarith

lemma fillHomotopy_face1 {X : Type} [TopologicalSpace X] {p₀ a b : X}
    (γa : Path p₀ a) (p : Path a b) (γb : Path p₀ b)
    (F : Path.Homotopy (γa.trans p) γb) :
    (fillHomotopy γa p γb F).comp (faceMap (1 : Fin 3).succAbove) = segOfPath γb := by
  ext u
  rw [← fromUnit_toUnit u]
  set t := toUnit u
  set w := faceMap (1 : Fin 3).succAbove (fromUnit t)
  have hcoo : (w : Fin 3 → ℝ) = ![1 - (t : ℝ), 0, (t : ℝ)] := face1_fromUnit t
  have hw0 : w 0 = 1 - (t : ℝ) := congrFun hcoo 0
  have hw1 : w 1 = 0 := congrFun hcoo 1
  have hw2 : w 2 = (t : ℝ) := congrFun hcoo 2
  have hu : uCoord w = t := by
    ext
    unfold uCoord
    dsimp
    rw [hw1, hw2]
    ring
  change F (sCoord w, uCoord w) = γb (toUnit (fromUnit t))
  rw [hu, toUnit_fromUnit]
  by_cases ht0 : t = 0
  · rw [ht0, F.source, γb.source]
  · by_cases ht1 : t = 1
    · rw [ht1, F.target, γb.target]
    · have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
      have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
      have hm_pos : 0 < mVal w := by
        unfold mVal
        rw [hw0, hw2]
        have hmin : 0 < min (1 - (t : ℝ)) (t : ℝ) := lt_min (by linarith) ht0'
        linarith
      have hd_eq : dVal w = mVal w := by
        unfold dVal
        rw [hw1, zero_add]
      have hs1 : sCoord w = 1 := by
        unfold sCoord
        rw [dif_neg (by linarith)]
        ext
        dsimp
        rw [hd_eq, div_self hm_pos.ne']
      rw [hs1, F.apply_one]
      rfl

/-! ### Chain contraction of degree-1 singular chains on a simply connected space -/

lemma face_zero_eval_zero {X : Type} [TopologicalSpace X] (η : C(Smp 1, X)) :
    (η.comp (faceMap (0 : Fin 2).succAbove)) (stdSimplex.vertex 0) =
      η (stdSimplex.vertex 1) := by
  change η (stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0)) = _
  rw [stdSimplex.map_vertex]
  rfl

lemma face_one_eval_zero {X : Type} [TopologicalSpace X] (η : C(Smp 1, X)) :
    (η.comp (faceMap (1 : Fin 2).succAbove)) (stdSimplex.vertex 0) =
      η (stdSimplex.vertex 0) := by
  change η (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0)) = _
  rw [stdSimplex.map_vertex]
  rfl

theorem exactAt_one_GChains (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    (GChains X).ExactAt 1 := by
  rw [(GChains X).exactAt_iff' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)]
  rw [ShortComplex.moduleCat_exact_iff]
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  let refPath : ∀ x : X, Path p₀ x := fun x => (PathConnectedSpace.joined p₀ x).somePath
  let refSeg : X → C(Smp 1, X) := fun x => segOfPath (refPath x)
  let φ : Ch 0 X →ₗ[ℤ] Ch 1 X :=
    Finsupp.lmapDomain ℤ ℤ (fun τ : C(Smp 0, X) => refSeg (τ (stdSimplex.vertex 0)))
  let fillSimplex : C(Smp 1, X) → C(Smp 2, X) := fun η =>
    let a := η (stdSimplex.vertex 0)
    let b := η (stdSimplex.vertex 1)
    let hhom : ((refPath a).trans (pathOfSimplex η)).Homotopic (refPath b) :=
      SimplyConnectedSpace.paths_homotopic _ _
    fillHomotopy (refPath a) (pathOfSimplex η) (refPath b) (Classical.choice hhom)
  let ψ : Ch 1 X →ₗ[ℤ] Ch 2 X := Finsupp.lmapDomain ℤ ℤ fillSimplex
  have hcontract : (bd X 1).comp ψ + φ.comp (bd X 0) = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro η
    apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply]
    have hψ : ψ (Finsupp.single η 1) = Finsupp.single (fillSimplex η) 1 := by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hψ, bd_single 1, Fin.sum_univ_three]
    rw [bd_single 0, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
      Int.reduceNeg, one_zsmul, neg_one_zsmul, map_add, map_neg]
    have hf0 : φ (Finsupp.single (η.comp (faceMap (0 : Fin 2).succAbove)) 1) =
        Finsupp.single (refSeg (η (stdSimplex.vertex 1))) 1 := by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, face_zero_eval_zero]
    have hf1 : φ (Finsupp.single (η.comp (faceMap (1 : Fin 2).succAbove)) 1) =
        Finsupp.single (refSeg (η (stdSimplex.vertex 0))) 1 := by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, face_one_eval_zero]
    rw [hf0, hf1]
    dsimp only [fillSimplex]
    rw [fillHomotopy_face0, fillHomotopy_face1, fillHomotopy_face2, segOfPath_pathOfSimplex]
    dsimp only [refSeg]
    abel
  intro z hz
  let z' : Ch 1 X := z
  have hz' : bd X 0 z' = 0 := hz
  have happ := congrArg (fun L : Ch 1 X →ₗ[ℤ] Ch 1 X => L z') hcontract
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at happ
  rw [hz', map_zero, add_zero] at happ
  exact ⟨ψ z', happ⟩

end SimplyConnectedH1Zero

theorem solution
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    IsZero (SP4Homology.H 1 X) := by
  have hexact : (SimplyConnectedH1Zero.GChains X).ExactAt 1 :=
    SimplyConnectedH1Zero.exactAt_one_GChains X
  have hzeroG : IsZero ((SimplyConnectedH1Zero.GChains X).homology 1) :=
    ((SimplyConnectedH1Zero.GChains X).exactAt_iff_isZero_homology 1).mp hexact
  let hIso : SP4Homology.H 1 X ≅ (SimplyConnectedH1Zero.GChains X).homology 1 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).mapIso
      (SimplyConnectedH1Zero.cgIso X)
  exact IsZero.of_iso hzeroG hIso
