-- Prove2me | solution 1 for MarshallHall.finite_core_free_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:06.042906+00:00
-- url     : https://prove2.me/submissions/1b626e33-de77-4096-933b-d00a203d617c

import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
import Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_2f.hex_bc.Thm_MarshallHall_basis_retraction_loop_of_subquiver_path
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_fe.hex_bb.Thm_MarshallHall_goodCore_path
import Theorems.hex_7d.hex_91.Thm_MarshallHall_goodCore_rootedConnected
import Theorems.hex_2c.hex_40.Thm_MarshallHall_good_loop_of_generator
import Theorems.hex_1f.hex_2e.Thm_MarshallHall_isFreeFactor_of_basis_support
import Theorems.hex_c7.hex_52.Thm_MarshallHall_leftCoset_mk_eq_one_iff
import Theorems.hex_ac.hex_8b.Thm_MarshallHall_repr_subsetBasisHom
import Theorems.hex_64.hex_18.Thm_MarshallHall_retractBasisElement_inv
import Theorems.hex_20.hex_2d.Thm_MarshallHall_retractBasisElement_mul
import Theorems.hex_f8.hex_17.Thm_MarshallHall_retractBasisElement_one
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_4c.hex_f2.Thm_MarshallHall_spanningTreeBasis_apply
import Theorems.hex_45.hex_55.Thm_MarshallHall_symPathHom_forget_cast_apply
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.forgetSubquiverPath_cons
attribute [local simp] MarshallHall.forgetSubquiverPath_nil
attribute [local simp] MarshallHall.rightMulEquiv_mk
attribute [local simp] MarshallHall.symPathHom_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk
attribute [local simp] MarshallHall.wordValue_nil



set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    (H : Subgroup (FreeGroup α))
    (A : Set (LeftCosetQuotient H)) [Fintype A]
    (base : A)
    (hbase : base.1 = Quotient.mk'' (1 : FreeGroup α))
    [MulAction (FreeGroup α) A]
    (S : Finset (FreeGroup α))
    (hS : Subgroup.closure (S : Set (FreeGroup α)) = H)
    (hS_core : ∀ s ∈ S, coreCondition A s.toWord)
    (word_action : ∀ (w : List (α × Bool)), coreCondition A w →
      ((FreeGroup.mk w : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H))
    (reach : ∀ z : MulAction.orbit (FreeGroup α) base, ∃ w,
      coreCondition A w ∧
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) =
          (z.1 : A).1) :
    Nonempty (MarshallHallWitness H) := by
  let O : Set A := MulAction.orbit (FreeGroup α) base
  let baseO : O := ⟨base, MulAction.mem_orbit_self base⟩
  let V := ActionCategory (FreeGroup α) O
  letI : IsFreeGroupoid V := freeActionGroupoidIsFree α O
  let K : Subgroup (FreeGroup α) := MulAction.stabilizer (FreeGroup α) baseO
  have gen_mem : ∀ s ∈ S, s ∈ K := by
    intro s hs
    have hs_action : ((FreeGroup.mk s.toWord : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue s.toWord) : LeftCosetQuotient H) :=
      word_action s.toWord (hS_core s hs)
    have hs_action' : (s • baseO : O).1.1 =
        (Quotient.mk'' s : LeftCosetQuotient H) := by
      change (s • base : A).1 = _
      simpa [wordValue_eq_freeGroup_mk, FreeGroup.mk_toWord] using hs_action
    apply (MulAction.mem_stabilizer_iff).2
    apply Subtype.ext
    apply Subtype.ext
    change (s • baseO : O).1.1 = base.1
    have hsH : s ∈ H := by
      rw [← hS]
      exact Subgroup.subset_closure hs
    rw [hs_action', (leftCoset_mk_eq_one_iff H s).2 hsH, hbase]
  have hHK : H ≤ K := by
    rw [← hS]
    exact (Subgroup.closure_le K).2 gen_mem
  have hKindex : K.index ≠ 0 := by
    dsimp [K]
    rw [MulAction.index_stabilizer]
    exact Nat.ne_of_gt ((Set.ncard_pos (s := MulAction.orbit (FreeGroup α) baseO)).2
      (MulAction.nonempty_orbit baseO))
  let q : O → LeftCosetQuotient H := fun z => (z.1 : A).1
  let P := goodSymmetricSubquiver H q
  let r : P := ActionCategory.objEquiv (FreeGroup α) O baseO
  have hroot : @RootedConnected
      (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r := by
    dsimp [P, q, r, V, O, baseO]
    exact goodCore_rootedConnected H A base word_action reach
  letI : @RootedConnected
      (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r := hroot
  let T := flatGeodesicSubtree P r
  let E := End (show V from root T)
  let eK : K ≃* E := by
    dsimp [K, E, T, r, P, q, V, O, baseO]
    exact ActionCategory.stabilizerIsoEnd (FreeGroup α) baseO
  let Pgen : Set (Quiver.Total (IsFreeGroupoid.Generators V)) :=
    {e | goodGeneratorEdge H q e.hom}
  let Y := basisSupport (T := T) Pgen
  have hP : ∀ {a b} (e : a ⟶ b), e ∈ P a b →
      goodSymmetricEdge H q e := by
    intro a b e he
    exact he
  have hQ : ∀ {a b} (e : a ⟶ b), e ∈ P a b →
      positiveEdgeOfSym e ∈ Pgen := by
    intro a b e he
    have he' := hP e he
    cases e with
    | inl f => exact he'
    | inr f => exact he'
  let HKH : Subgroup K := Subgroup.comap K.subtype H
  let HE : Subgroup E := Subgroup.map (eK : K →* E) HKH
  have hH : H ≃* HE :=
    (subgroupComapEquiv H K hHK).trans (MulEquiv.subgroupMap eK HKH)
  have hq : q (ActionCategory.objEquiv (FreeGroup α) O baseO).back =
      Quotient.mk'' (1 : FreeGroup α) := by
    change base.1 = _
    exact hbase
  have hY : ∀ y : Y, (spanningTreeBasis T) y ∈ HE := by
    change ∀ y : Y, (spanningTreeBasis T) y ∈
      Subgroup.map (eK : K →* E) HKH
    intro y
    have hyP : y.1.1 ∈ Pgen := by
      exact y.2
    have heGood : goodGeneratorEdge H q y.1.1.hom := by
      exact hyP
    have hloop := good_loop_of_generator H q P r hP y.1.1.hom heGood
    have hloopH : (IsFreeGroupoid.SpanningTree.loopOfHom T
        (IsFreeGroupoid.of y.1.1.hom)).val ∈ H := by
      apply (leftCoset_mk_eq_one_iff H _).1
      dsimp at hloop
      have hroot' : (root T).back =
          (ActionCategory.objEquiv (FreeGroup α) O baseO).back := by
        rfl
      rw [hroot', hq] at hloop
      simpa [leftMulEquiv_mk] using hloop
    have hloopK : eK.symm (spanningTreeBasis T y) ∈ HKH := by
      change (eK.symm (spanningTreeBasis T y)).val ∈ H
      rw [spanningTreeBasis_apply]
      exact hloopH
    apply Subgroup.mem_map.mpr
    refine ⟨eK.symm (spanningTreeBasis T y), hloopK, ?_⟩
    exact eK.apply_symm_apply _
  have hgen_retract : ∀ (s : FreeGroup α) (hs : s ∈ S),
      retractBasisElement (spanningTreeBasis T) Y
          (eK ⟨s, gen_mem s hs⟩) = eK ⟨s, gen_mem s hs⟩ := by
    intro s hs
    let ks : K := ⟨s, gen_mem s hs⟩
    change retractBasisElement (spanningTreeBasis T) Y (eK ks) = eK ks
    obtain ⟨p, hp⟩ := goodCore_path H A base word_action
      s.toWord (hS_core s hs)
    dsimp [O, baseO, V, P, q] at p hp
    have hs_fix : (s • baseO : O) = baseO :=
      (MulAction.mem_stabilizer_iff.mp (gen_mem s hs))
    have hmk : FreeGroup.mk s.toWord = s := FreeGroup.mk_toWord
    let end0 : P :=
      ActionCategory.objEquiv (FreeGroup α) O
        ((FreeGroup.mk s.toWord : FreeGroup α) • baseO)
    let p_main : @Path (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r end0 := by
      simpa [T, V, P, q, O, baseO, end0, r] using p
    have hroot_eq : (root T : V) = r := by
      rfl
    have hend_eq : (root T : V) = end0 := by
      dsimp [end0]
      rw [hmk, hs_fix]
      rfl
    let p_root : @Path (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver
        (root T) (root T) :=
      p_main.cast hroot_eq.symm hend_eq.symm
    have hpath := basis_retraction_loop_of_subquiver_path
      (G := V) (T := T) Pgen P hQ p_root
    let t := IsFreeGroupoid.SpanningTree.treeHom T
      (root (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) T))
    have htree_val : t.val = (1 : FreeGroup α) := by
      dsimp [t]
      rw [IsFreeGroupoid.SpanningTree.treeHom_eq T
        (default : Path (root T) (root T))]
      have hdef : (default : Path (root T) (root T)) =
          (Path.nil : Path (root T) (root T)) := Subsingleton.elim _ _
      rw [hdef]
      rfl
    have htree_val_single : t.val =
        (𝟙 (CategoryTheory.SingleObj.star (FreeGroup α))) := by
      rw [SingleObj.id_as_one]
      exact htree_val
    have hloop :
        IsFreeGroupoid.SpanningTree.loopOfHom T
            (symPathHom (G := V)
              (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
                (show T from root T)))
              (forgetSubquiverPath (P := P) p_root)) =
          symPathHom (G := V)
            (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
              (show T from root T)))
            (forgetSubquiverPath (P := P) p_root) := by
      apply Subtype.ext
      rw [IsFreeGroupoid.SpanningTree.loopOfHom]
      simp only [ActionCategory.comp_val]
      have hinv_val : (inv t).val = (1 : FreeGroup α) := by
        have h := congrArg (fun f => f.val) (IsIso.hom_inv_id t)
        rw [ActionCategory.comp_val, ActionCategory.id_val,
          htree_val_single, SingleObj.id_as_one] at h
        simpa only [mul_one] using h
      rw [hinv_val, htree_val]
      change (1 : FreeGroup α) *
        (symPathHom (G := V)
          (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
            (show T from root T)))
          (forgetSubquiverPath (P := P) p_root)).val * 1 = _
      simp only [one_mul, mul_one]
    have hplabel :
        (symPathHom (G := V)
          (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
            (show T from root T)))
          (forgetSubquiverPath (P := P) p_root)).val = s := by
      have hp_main :
          (symPathHom (G := V)
            (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
              (show V from r)))
            (forgetSubquiverPath (P := P) p_main)).val =
            FreeGroup.mk s.toWord := by
        simpa [p_main, end0, T, V, P, q, O, baseO, r] using hp
      have hcast :
          (show FreeGroup α from (symPathHom (G := V)
            (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
              (show T from root T)))
            (forgetSubquiverPath (P := P) p_root)).val) =
          (show FreeGroup α from (symPathHom (G := V)
            (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
              (show V from r)))
            (forgetSubquiverPath (P := P) p_main)).val) := by
        let label : ∀ {x y : V},
            @Quiver.Hom V (CategoryStruct.toQuiver) x y → FreeGroup α :=
          fun {x y} h => (show FreeGroup α from h.val)
        dsimp [p_root]
        exact symPathHom_forget_cast_apply
          (G := V) (f := label) p_main hroot_eq.symm hend_eq.symm
      change (show FreeGroup α from
        (symPathHom (G := V)
          (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
            (show T from root T)))
          (forgetSubquiverPath (P := P) p_root)).val) = s
      rw [hcast, hp_main, hmk]
    have heq : eK ks =
        IsFreeGroupoid.SpanningTree.loopOfHom T
            (symPathHom (G := V)
              (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
                (show T from root T)))
              (forgetSubquiverPath (P := P) p_root)) := by
      apply Subtype.ext
      change s = _
      rw [hloop]
      exact hplabel.symm
    rw [heq]
    exact hpath
  have hfix : ∀ (g : FreeGroup α) (hg : g ∈ H),
      retractBasisElement (spanningTreeBasis T) Y
          (eK ⟨g, hHK hg⟩) = eK ⟨g, hHK hg⟩ := by
    intro g hg
    have hg' : g ∈ Subgroup.closure (S : Set (FreeGroup α)) := by
      rw [hS]
      exact hg
    refine Subgroup.closure_induction
      (p := fun x hx =>
        retractBasisElement (spanningTreeBasis T) Y
            (eK ⟨x, hHK (by rw [← hS]; exact hx)⟩) =
          eK ⟨x, hHK (by rw [← hS]; exact hx)⟩) ?_ ?_ ?_ ?_ hg'
    · intro x hx
      simpa using hgen_retract x hx
    · change retractBasisElement (spanningTreeBasis T) Y
        (eK (1 : K)) = eK (1 : K)
      rw [eK.map_one]
      exact retractBasisElement_one (spanningTreeBasis T) Y
    · intro x y hx hy ihx ihy
      have hxH : x ∈ H := by rw [← hS]; exact hx
      have hyH : y ∈ H := by rw [← hS]; exact hy
      have hxy : x * y ∈ Subgroup.closure (S : Set (FreeGroup α)) :=
        mul_mem hx hy
      have hxyH : x * y ∈ H := by rw [← hS]; exact hxy
      have hkxy : (⟨x * y, hHK hxyH⟩ : K) =
          (⟨x, hHK hxH⟩ : K) * ⟨y, hHK hyH⟩ := by rfl
      change retractBasisElement (spanningTreeBasis T) Y
          (eK (⟨x * y, hHK hxyH⟩ : K)) =
        eK (⟨x * y, hHK hxyH⟩ : K)
      rw [hkxy, eK.map_mul, retractBasisElement_mul]
      have hm := congrArg₂ (fun a b => a * b) ihx ihy
      change _ ≫ _ = _ ≫ _
      exact hm
    · intro x hx ih
      have hxH : x ∈ H := by rw [← hS]; exact hx
      have hxi : x⁻¹ ∈ Subgroup.closure (S : Set (FreeGroup α)) :=
        inv_mem hx
      have hxiH : x⁻¹ ∈ H := by rw [← hS]; exact hxi
      have hkxi : (⟨x⁻¹, hHK hxiH⟩ : K) =
          (⟨x, hHK hxH⟩ : K)⁻¹ := by rfl
      change retractBasisElement (spanningTreeBasis T) Y
          (eK (⟨x⁻¹, hHK hxiH⟩ : K)) =
        eK (⟨x⁻¹, hHK hxiH⟩ : K)
      rw [hkxi, eK.map_inv, retractBasisElement_inv]
      have hi := congrArg (fun z : E => z⁻¹) ih
      exact hi
  let X : Set (Quiver.Total (IsFreeGroupoid.Generators V)) :=
    (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ
  have hHsupport : ∀ h : HE, ∃ w : FreeGroup Y,
      (spanningTreeBasis T).repr (h : E) =
        FreeGroup.map (fun y : Y => (y : X)) w := by
    intro h
    have hm : (h : E) ∈ Subgroup.map (eK : K →* E) HKH := h.2
    rcases Subgroup.mem_map.mp hm with ⟨k, hk, hkh⟩
    have hkH : (k : FreeGroup α) ∈ H := by
      exact hk
    have hfix_h :
        retractBasisElement (spanningTreeBasis T) Y (h : E) = h := by
      rw [← hkh]
      simpa using hfix k.val hkH
    let w : FreeGroup Y :=
      basisRetraction Y ((spanningTreeBasis T).repr (h : E))
    refine ⟨w, ?_⟩
    have hret :
        ((subsetBasisHom (spanningTreeBasis T) Y w :
          generatedByBasis (spanningTreeBasis T) Y) : E) = h := by
      simpa [retractBasisElement, w] using hfix_h
    calc
      (spanningTreeBasis T).repr (h : E) =
          (spanningTreeBasis T).repr
            ((subsetBasisHom (spanningTreeBasis T) Y w :
              generatedByBasis (spanningTreeBasis T) Y) : E) := by
        exact congrArg (spanningTreeBasis T).repr hret.symm
      _ = FreeGroup.map (fun y : Y => (y : X)) w :=
        repr_subsetBasisHom (spanningTreeBasis T) Y w
  have hHEfactor : IsFreeFactor HE :=
    isFreeFactor_of_basis_support HE (spanningTreeBasis T) Y hY hHsupport
  obtain ⟨wE⟩ := hHEfactor
  let wK : FreeFactorWitness HKH :=
    FreeFactorWitness.pullback eK (eK.subgroupMap HKH) wE (by
      intro k
      rfl)
  letI : Group wK.complement := wK.complementGroup
  let equivH : Monoid.Coprod (H : Type u) wK.complement ≃* (K : Type u) :=
    (MulEquiv.coprodCongr (subgroupComapEquiv H K hHK)
      (MulEquiv.refl wK.complement)).trans wK.equiv
  exact ⟨{
    K := K
    hHK := hHK
    finiteIndex := hKindex
    complement := wK.complement
    equiv := equivH
    inclusion := by
      intro h
      change wK.equiv (Monoid.Coprod.inl
        (subgroupComapEquiv H K hHK h)) = ⟨h.1, hHK h.2⟩
      rw [wK.inclusion]
      rfl
  }⟩
end MarshallHall
