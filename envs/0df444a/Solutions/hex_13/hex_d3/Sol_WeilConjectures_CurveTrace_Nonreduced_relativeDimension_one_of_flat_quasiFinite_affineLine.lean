-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.relativeDimension_one_of_flat_quasiFinite_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:45:45.267172+00:00
-- url     : https://prove2.me/submissions/7419bb91-56f1-437d-b3d7-05582f29a314

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.relativeDimension_one_of_flat_quasiFinite_affineLine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced

section Topo

attribute [local instance] specializationOrder

private theorem cd_dimA1 (K : Type) [Field K] : topologicalKrullDim (Spec (.of (Polynomial K))) = 1 := by
  have h := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Polynomial K)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
  exact h

private theorem cd_dim_le_one {K : Type} [Field K] {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial K)))
    [LocallyQuasiFinite u] : topologicalKrullDim X ≤ 1 := by
  have hmono : Monotone (u : X → Spec (.of (Polynomial K))) := fun a b (h : b ⤳ a) ↦
    (h.map u.continuous : u b ⤳ u a)
  have h := Order.krullDim_le_of_krullDim_preimage_le' (m := 0) (u : X → Spec (.of (Polynomial K))) hmono
    (fun y ↦ by
      refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun a b hab ↦ ?_
      have := (u.isDiscrete_preimage_singleton y).to_subtype
      have hab' : (b : X) ⤳ (a : X) := hab
      have hs : b ⤳ a := Topology.IsInducing.subtypeVal.specializes_iff.mp hab'
      rw [hs.eq])
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints, ← cd_dimA1 K,
    topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
  simpa using h

end Topo

private theorem cd_generic_not_open {k : Type} [Field k] [Infinite k] :
    ¬ IsOpen ({genericPoint (Spec (.of (Polynomial k)))} : Set (Spec (.of (Polynomial k)))) := by
  intro hO
  let ξ : PrimeSpectrum (Polynomial k) := genericPoint (Spec (.of (Polynomial k)))
  let p0 : PrimeSpectrum (Polynomial k) := ⟨⊥, Ideal.bot_prime⟩
  have hξ0 : ξ.asIdeal = ⊥ := by
    have h : ξ ⤳ p0 := genericPoint_specializes (p0 : Spec (.of (Polynomial k)))
    exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes ξ p0).mpr h)
  obtain ⟨_, ⟨f, rfl⟩, hξf, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial k)).exists_subset_of_mem_open
      (Set.mem_singleton ξ) hO
  have hf : f ≠ 0 := by
    intro h0
    apply hξf
    rw [h0, hξ0]
    exact Ideal.zero_mem ⊥
  obtain ⟨a, ha⟩ : ∃ a : k, f.eval a ≠ 0 := by
    by_contra! h
    exact hf (Polynomial.eq_zero_of_infinite_isRoot f
      (Set.infinite_univ.mono fun x _ ↦ h x))
  let P : PrimeSpectrum (Polynomial k) := ⟨RingHom.ker (Polynomial.evalRingHom a), RingHom.ker_isPrime _⟩
  have hP : P ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial k))) := ha
  have hPξ : P = ξ := hsub hP
  have hX : (Polynomial.X - Polynomial.C a : Polynomial k) ∈ P.asIdeal := by
    simp [P, RingHom.mem_ker]
  rw [hPξ, hξ0, Ideal.mem_bot] at hX
  exact Polynomial.X_sub_C_ne_zero a hX

private theorem cd_component_dim {k : Type} [Field k] [Infinite k] {X : Scheme.{0}}
    (u : X ⟶ Spec (.of (Polynomial k))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (C : irreducibleComponents X) : topologicalKrullDim C.val = 1 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian u
  have : UniversallyOpen u := UniversallyOpen.of_flat u
  let η := C.property.1.genericPoint
  have hη : IsGenericPoint η C.val := genericPoints.isGenericPoint_ofComponent C
  have hηC : η ∈ C.val := hη.mem

  have hmaxη : ∀ ξ' : X, ξ' ⤳ η → ξ' = η := by
    intro ξ' h
    have h1 : C.val ⊆ closure {ξ'} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h)) isClosed_closure
    have h2 : closure {ξ'} ⊆ C.val := C.property.2 isIrreducible_singleton.closure h1
    have h3 : ξ' ∈ C.val := h2 (subset_closure rfl)
    exact (h.antisymm (hη.specializes h3)).eq

  have hmaxu : ∀ a, a ⤳ u η → a = u η := by
    intro a ha
    obtain ⟨x', hx', rfl⟩ := Flat.generalizingMap u ha
    rw [hmaxη x' hx']
  have hgen : genericPoint (Spec (.of (Polynomial k))) = u η := hmaxu _ (genericPoint_specializes _)

  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  have hemb : IsOpenEmbedding (Subtype.val : V → X) := V.isOpen.isOpenEmbedding_subtypeVal
  have hCV : (Subtype.val ⁻¹' C.val : Set V) ∈ irreducibleComponents V :=
    preimage_mem_irreducibleComponents C.property hemb ⟨η, hηC, ⟨η, hηV⟩, rfl⟩
  obtain ⟨o, ho, hone, hosub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hCV
  let W : Set X := Subtype.val '' o
  have hWo : IsOpen W := hemb.isOpenMap _ ho
  have hWC : W ⊆ C.val := by
    rintro _ ⟨w, hw, rfl⟩
    exact hosub hw
  have hηW : η ∈ W := (hη.mem_open_set_iff hWo).2 (by
    obtain ⟨w, hw⟩ := hone
    exact ⟨w.1, hWC ⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩)

  obtain ⟨w, hwW, hwu⟩ : ∃ w ∈ W, u w ≠ u η := by
    by_contra! h
    apply cd_generic_not_open (k := k)
    have : u '' W = {u η} :=
      Set.Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact h w hw) (by
        rintro _ rfl; exact ⟨η, hηW, rfl⟩)
    rw [hgen, ← this]
    exact u.isOpenMap _ hWo
  have hwC : w ∈ C.val := hWC hwW
  have hwη : w ≠ η := fun h ↦ hwu (by rw [h])

  have hUpper : topologicalKrullDim C.val ≤ 1 :=
    (topologicalKrullDim_subspace_le X C.val).trans (cd_dim_le_one u)
  have hLower : 1 ≤ topologicalKrullDim C.val := by
    rw [topologicalKrullDim, Order.one_le_krullDim_iff]
    let wC : C.val := ⟨w, hwC⟩
    let ηC : C.val := ⟨η, hηC⟩
    have hsp : ηC ⤳ wC := Topology.IsInducing.subtypeVal.specializes_iff.mp (hη.specializes hwC)
    refine ⟨⟨closure {wC}, isIrreducible_singleton.closure, isClosed_closure⟩,
      ⟨closure {ηC}, isIrreducible_singleton.closure, isClosed_closure⟩, ?_⟩
    refine lt_of_le_of_ne (show closure {wC} ⊆ closure {ηC} from specializes_iff_closure_subset.mp hsp) ?_
    intro heq
    have h1 : ηC ∈ closure ({wC} : Set C.val) := by
      have := congrArg (fun Z : IrreducibleCloseds C.val ↦ (Z : Set C.val)) heq
      simp only [IrreducibleCloseds.coe_mk] at this
      rw [this]
      exact subset_closure rfl
    have h2 : wC ⤳ ηC := specializes_iff_mem_closure.mpr h1
    exact hwη (congrArg Subtype.val (h2.antisymm hsp).eq)
  exact le_antisymm hUpper hLower

private noncomputable def cd_fibreHomeo {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (s : Spec (.of k)) :
    f.fiber s ≃ₜ X := by
  have hbase : f ⁻¹' ({s} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  exact (f.fiberHomeo s).trans ((Homeomorph.setCongr hbase).trans (Homeomorph.Set.univ X))

/-- A flat quasi-finite scheme over the affine line has relative dimension one -/
theorem _root_.solution {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial k))) [Flat u] [LocallyOfFinitePresentation u]
    [LocallyQuasiFinite u] (g : Spec (.of (Polynomial k)) ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    (u ≫ g).HasRelativeDimension 1 := by
  refine ⟨inferInstance, fun s Z ↦ ?_⟩
  let e := cd_fibreHomeo (u ≫ g) s
  have hne : (Z.val ∩ Set.range e.symm).Nonempty := by
    obtain ⟨z, hz⟩ := Z.property.1.nonempty
    exact ⟨z, hz, e z, e.symm_apply_apply z⟩
  let C : irreducibleComponents X :=
    ⟨e.symm ⁻¹' Z.val, preimage_mem_irreducibleComponents Z.property e.symm.isOpenEmbedding hne⟩
  let eC : Z.val ≃ₜ C.val := e.subtype (fun x ↦ by simp [C])
  exact (eC.isHomeomorph.topologicalKrullDim_eq eC).trans (cd_component_dim u C)

end WeilConjectures.CurveTrace.Nonreduced

end
