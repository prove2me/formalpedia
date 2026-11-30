-- Prove2me | solution 1 for MoserTardos.Inst.descF_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:41.094056+00:00
-- url     : https://prove2.me/submissions/8836f0a4-ad7f-4d2d-b820-033e18ef4777

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec
public import Theorems.hex_e3.hex_ef.Thm_MoserTardos_Inst_le_of_isDesc
public import Theorems.hex_3b.hex_cc.Thm_MoserTardos_Inst_par_rightUnique
public import Theorems.hex_53.hex_8b.Thm_MoserTardos_Inst_mem_descF
public import Theorems.hex_3e.hex_60.Thm_MoserTardos_Inst_child_unique

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
open Classical
namespace MoserTardos.Inst
theorem _root_.solution (hs : I.logAt T s = some j₀) {r : ℕ} {a : Fin n} (hr : I.Mem T s r)
    (ha : I.logAt T r = some a) :
    (I.descF T s r).val = r ::ₘ (univ : Finset (I.nbrIncl a)).val.bind fun k =>
      if h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some k.1 then
        (I.descF T s (Nat.find h)).val else 0 := by
  have hchild : ∀ {c}, I.par T s c = some r → ∃ k : I.nbrIncl a,
      ∃ h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some k.1, Nat.find h = c := by
    intro c hc
    obtain ⟨-, -, ⟨x, y, hx, hy, hxy⟩, -⟩ := I.par_spec hc
    rw [ha] at hy
    obtain rfl := Option.some.inj hy
    have h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some x := ⟨c, hc, hx⟩
    exact ⟨⟨x, hxy⟩, h, I.child_unique hs (Nat.find_spec h) ⟨hc, hx⟩⟩
  refine (Multiset.Nodup.ext (I.descF T s r).nodup ?_).2 fun x => ?_
  · refine Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_bind.2 ⟨?_, ?_⟩⟩
    · rw [Multiset.mem_bind]
      rintro ⟨k, -, hk⟩
      split_ifs at hk with h
      · have h1 := (I.par_spec (Nat.find_spec h).1).1
        have h2 := I.le_of_isDesc (I.mem_descF.1 hk)
        omega
      · simp at hk
    · intro k _
      split_ifs
      · exact (I.descF T s _).nodup
      · exact Multiset.nodup_zero
    · refine Multiset.Nodup.pairwise (fun k _ k' _ hkk' => ?_) (univ : Finset (I.nbrIncl a)).nodup
      simp only [Function.onFun]
      split_ifs with h h'
      · refine Multiset.disjoint_left.2 fun {x} hx hx' => ?_
        have hc := Nat.find_spec h
        have hc' := Nat.find_spec h'
        have hne : Nat.find h ≠ Nat.find h' := by
          intro he
          rw [he, hc'.2] at hc
          exact hkk' (Subtype.ext (Option.some.inj hc.2).symm)
        rcases Relation.ReflTransGen.total_of_right_unique I.par_rightUnique
          (I.mem_descF.1 hx) (I.mem_descF.1 hx') with hd | hd
        · rcases (Relation.ReflTransGen.cases_head_iff).1 hd with he | ⟨y, hy, hyd⟩
          · exact hne he
          · rw [hc.1] at hy
            obtain rfl := Option.some.inj hy
            have := I.le_of_isDesc hyd
            have := (I.par_spec hc'.1).1
            omega
        · rcases (Relation.ReflTransGen.cases_head_iff).1 hd with he | ⟨y, hy, hyd⟩
          · exact hne he.symm
          · rw [hc'.1] at hy
            obtain rfl := Option.some.inj hy
            have := I.le_of_isDesc hyd
            have := (I.par_spec hc.1).1
            omega
      all_goals exact Multiset.disjoint_left.2 fun {x} hx hx' => by simp at hx hx'
  · rw [Multiset.mem_cons, Multiset.mem_bind, Finset.mem_val, I.mem_descF]
    constructor
    · intro hx
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hx with rfl | ⟨c, hxc, hc⟩
      · exact Or.inl rfl
      · obtain ⟨k, h, hk⟩ := hchild hc
        refine Or.inr ⟨k, Finset.mem_univ_val k, ?_⟩
        rw [dif_pos h, hk]
        exact I.mem_descF.2 hxc
    · rintro (rfl | ⟨k, -, hk⟩)
      · exact Relation.ReflTransGen.refl
      · split_ifs at hk with h
        · exact Relation.ReflTransGen.tail (I.mem_descF.1 hk) (Nat.find_spec h).1
        · simp at hk
end MoserTardos.Inst
