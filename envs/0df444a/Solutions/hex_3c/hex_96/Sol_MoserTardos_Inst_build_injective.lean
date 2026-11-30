-- Prove2me | solution 1 for MoserTardos.Inst.build_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:47:36.319223+00:00
-- url     : https://prove2.me/submissions/3225c727-c52d-4964-96ca-2c4754944607

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_38.hex_26.Thm_MoserTardos_Inst_mem_self
public import Theorems.hex_2c.hex_6f.Thm_MoserTardos_Inst_le_of_mem
public import Theorems.hex_49.hex_f9.Thm_MoserTardos_Inst_dp_lt
public import Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem
public import Theorems.hex_41.hex_68.Thm_MoserTardos_Inst_mem_descF_self_iff
public import Theorems.hex_43.hex_fb.Thm_MoserTardos_Inst_verts_build_root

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
theorem _root_.solution {a₀ : α} {L d : ℕ} {T' : ι × Fin L → α} {s₁ s₂ : ℕ}
    (h₁ : I.logAt (extend a₀ T') s₁ = some j₀) (h₂ : I.logAt (extend a₀ T') s₂ = some j₀)
    (hd₁ : s₁ ≤ d) (hd₂ : s₂ ≤ d)
    (h : I.build (extend a₀ T') s₁ d s₁ j₀ = I.build (extend a₀ T') s₂ d s₂ j₀) : s₁ = s₂ := by
  classical
  set T := extend a₀ T'
  -- the number of vertices labelled `j₀` in the witness tree of `s`
  have hcount : ∀ {s}, I.logAt T s = some j₀ → s ≤ d →
      Multiset.card ((I.verts (d + 1) j₀ (I.build T s d s j₀) 0).filter fun v => v.1 = j₀) =
        ((range (s + 1)).filter fun u => I.logAt T u = some j₀).card := by
    intro s hs hsd
    rw [I.verts_build_root hs hsd, Multiset.filter_map, Multiset.card_map]
    show ((I.descF T s s).filter _).card = _
    congr 1
    ext u
    simp only [mem_filter, mem_range, I.mem_descF_self_iff, Function.comp_apply]
    constructor
    · rintro ⟨hm, hl⟩
      exact ⟨Nat.lt_succ_of_le (I.le_of_mem hm), (I.logAt_of_mem hs hm).trans (congrArg _ hl)⟩
    · rintro ⟨hus, hl⟩
      have hm : I.Mem T s u := by
        rcases (Nat.lt_succ_iff.1 hus).lt_or_eq with hlt | rfl
        · exact (I.dp_lt hlt le_rfl ⟨j₀, j₀, hl, hs, mem_insert_self _ _⟩ I.mem_self).1
        · exact I.mem_self
      refine ⟨hm, ?_⟩
      have := I.logAt_of_mem hs hm
      rw [hl] at this
      exact (Option.some.inj this).symm
  have hc := hcount h₁ hd₁
  rw [h, hcount h₂ hd₂] at hc
  by_contra hne
  have hmono : ∀ {a b : ℕ}, a < b → I.logAt T b = some j₀ →
      ((range (a + 1)).filter fun u => I.logAt T u = some j₀).card <
        ((range (b + 1)).filter fun u => I.logAt T u = some j₀).card := by
    intro a b hab hb
    refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨b, ?_, ?_⟩)
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · simp [hb]
    · simp only [mem_filter, mem_range, not_and]
      intro hb'
      omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hc (hmono hlt h₂).ne'
  · exact absurd hc (hmono hlt h₁).ne
end MoserTardos.Inst
