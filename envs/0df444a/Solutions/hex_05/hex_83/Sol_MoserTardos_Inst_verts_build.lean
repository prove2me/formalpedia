-- Prove2me | solution 1 for MoserTardos.Inst.verts_build
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:59:20.257665+00:00
-- url     : https://prove2.me/submissions/735c62fa-ca9a-46c1-8509-274922d08f00

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec
public import Theorems.hex_03.hex_e1.Thm_MoserTardos_Inst_mem_of_isDesc
public import Theorems.hex_33.hex_40.Thm_MoserTardos_Inst_descF_eq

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
namespace MoserTardos.Inst
theorem _root_.solution (hs : I.logAt T s = some j₀) :
    ∀ (d r : ℕ) (a : Fin n), I.Mem T s r → I.logAt T r = some a → r ≤ d →
      I.verts (d + 1) a (I.build T s d r a) (I.dp T s r) =
        (I.descF T s r).val.map fun u => (I.lab T j₀ u, I.dp T s u)
  | 0, r, a, hr, ha, hrd => by
    classical
    obtain rfl : r = 0 := by omega
    rw [I.descF_eq hs hr ha, Multiset.map_cons]
    have hlab : I.lab T j₀ 0 = a := by simp [lab, ha]
    rw [hlab]
    unfold verts
    congr 1
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun k _ => ?_
    rw [dif_neg]
    · rfl
    · rintro ⟨u, hu, -⟩
      have := (I.par_spec hu).1
      omega
  | d + 1, r, a, hr, ha, hrd => by
    classical
    rw [I.descF_eq hs hr ha, Multiset.map_cons]
    have hlab : I.lab T j₀ r = a := by simp [lab, ha]
    rw [hlab]
    unfold verts
    congr 1
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun k _ => ?_
    by_cases h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some k.1
    · rw [dif_pos h]
      have hc := Nat.find_spec h
      obtain ⟨hlt, -, -, hcm, -, hd⟩ := I.par_spec hc.1
      have hb : I.build T s (d + 1) r a k = some (I.build T s d (Nat.find h) k) := by
        simp only [build, dif_pos h]
      simp only [hb]
      rw [← solution hs d (Nat.find h) k (I.mem_of_isDesc
        (Relation.ReflTransGen.single hc.1) hr) hc.2 (by omega), hd]
    · rw [dif_neg h]
      have hb : I.build T s (d + 1) r a k = none := by
        simp only [build, dif_neg h]
      simp only [hb]
      rfl
end MoserTardos.Inst
