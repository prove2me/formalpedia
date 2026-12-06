-- Prove2me | solution 1 for ssc_d1_child_ports
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:31.620095+00:00
-- url     : https://prove2.me/submissions/ff76f0c8-1f0a-4182-84f3-9a67505b36b2

import Definitions.hex_f0.hex_22.Def_SscChildPorts
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
private theorem injectTagged {K : Type} {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (g : Fin r) : Function.Injective (L.childSlot g) := by
  let tag : ({e : Fin n // L.rowSide e=g} ⊕ {e : Fin n // L.colSide e=g}) → K × (Fin (2^a) ⊕ Fin (2^a)) :=
    fun port => match port with
      | .inl e => ((L.place e.val).1,.inl (L.place e.val).2)
      | .inr e => ((L.place e.val).1,.inr (L.place e.val).2)
  have sep : Function.Injective tag := by
    rintro (x|x) (y|y) h <;> simp [tag] at h
    · exact congrArg Sum.inl (Subtype.ext (inj (Prod.ext h.1 h.2)))
    · exact congrArg Sum.inr (Subtype.ext (inj (Prod.ext h.1 h.2)))
  exact sep.comp (L.numberedPorts g).injective

theorem solution {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (injective : Function.Injective L.place) (g : Fin r) :
    Function.Injective (L.childSlot g) ∧
    (∀ k, (L.packetPortList g k).length≤2*2^a) ∧
    (((List.finRange (Fintype.card K)).flatMap (fun k =>
      L.packetPortList g ((Fintype.equivFin K).symm k))).Perm (List.finRange (L.edgeCount g))) ∧
    ∀ (x : Fin (L.edgeCount g) → Bool) (ports : List (Fin n)),
      let code := L.childBits g x
      let bits := Ssc.D1.groupBits L.rowSide L.colSide g code
      (∀ h : ∀ e∈ports, L.rowSide e=g, (L.rowPortList g ports h).map x =
        ports.map (Ssc.D1.localBits L.rowSide g bits.1)) ∧
      (∀ h : ∀ e∈ports, L.colSide e=g, (L.colPortList g ports h).map x =
        ports.map (Ssc.D1.localBits L.colSide g bits.2)) := by
  classical
  have inj := injectTagged L injective g
  refine ⟨inj,?_,?_,?_⟩
  · intro k
    let E := Finset.univ.filter (fun v => (L.childSlot g v).1=k)
    have mem (v) : v∈L.packetPortList g k ↔ (L.childSlot g v).1=k := by simp [Ssc.D1.TileLayout.packetPortList]
    have same : (L.packetPortList g k).toFinset=E := by ext v; simpa [E] using mem v
    have len := List.toFinset_card_of_nodup ((List.nodup_finRange _).filter (fun v => decide ((L.childSlot g v).1=k)))
    change (L.packetPortList g k).toFinset.card=(L.packetPortList g k).length at len
    rw [←len,same]
    let num := fun j : E => (L.childSlot g j.val).2
    have sep : Function.Injective num := by
      intro x y eq
      apply Subtype.ext
      exact inj (Prod.ext ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) eq)
    simpa [two_mul] using Fintype.card_le_of_injective num sep
  · let edge := fun j => Fintype.equivFin K (L.childSlot g j).1
    let ports := fun k : Fin (Fintype.card K) => L.packetPortList g ((Fintype.equivFin K).symm k)
    have mem (j) (k) : j∈ports k ↔ edge j=k := by
      simp [ports,edge,Ssc.D1.TileLayout.packetPortList,Equiv.eq_symm_apply]
    have nodup : ((List.finRange (Fintype.card K)).flatMap ports).Nodup := by
      apply List.pairwise_flatMap.mpr
      refine ⟨fun _ _ => (List.nodup_finRange _).filter _,?_⟩
      apply (List.nodup_finRange _).imp
      intro k t diff x hx y hy eq
      exact diff (((mem x k).mp hx).symm.trans ((congrArg edge eq).trans ((mem y t).mp hy)))
    apply (List.perm_ext_iff_of_nodup nodup (List.nodup_finRange _)).mpr
    intro j
    exact iff_of_true (List.mem_flatMap.mpr ⟨edge j,List.mem_finRange _,(mem j _).mpr rfl⟩) (List.mem_finRange _)
  · intro x ports
    let bits := (Equiv.sumArrowEquivProdArrow _ _ Bool) ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)) x)
    have read : Ssc.D1.groupBits L.rowSide L.colSide g (L.childBits g x)=bits :=
      (Ssc.D1.groupBits L.rowSide L.colSide g).apply_symm_apply _
    dsimp only
    rw [read]
    constructor
    · intro h
      unfold Ssc.D1.TileLayout.rowPortList
      rw [List.map_map]
      conv_rhs => rw [←List.attach_map_val]
      apply List.map_congr_left
      intro v _
      rw [Ssc.D1.localBits,dif_pos (h v.val v.property)]
      rfl
    · intro h
      unfold Ssc.D1.TileLayout.colPortList
      rw [List.map_map]
      conv_rhs => rw [←List.attach_map_val]
      apply List.map_congr_left
      intro v _
      rw [Ssc.D1.localBits,dif_pos (h v.val v.property)]
      rfl
