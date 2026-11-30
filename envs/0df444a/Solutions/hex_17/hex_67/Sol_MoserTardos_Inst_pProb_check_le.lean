-- Prove2me | solution 1 for MoserTardos.Inst.pProb_check_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:43:53.576765+00:00
-- url     : https://prove2.me/submissions/dff6d143-6987-4a11-9661-aca9f357d44d

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Theorems.hex_47.hex_24.Thm_MoserTardos_Inst_mem_nbrIncl_of_mem_vbl
public import Theorems.hex_89.hex_ce.Thm_MoserTardos_Inst_weight_eq_prod
public import Theorems.hex_40.hex_10.Thm_MoserTardos_Inst_idx_lt_idx
public import Theorems.hex_5a.hex_5b.Thm_MoserTardos_Inst_idx_lt_card
public import Theorems.hex_be.hex_0d.Thm_MoserTardos_tableLaw_isPMF
public import Theorems.hex_fe.hex_27.Thm_MoserTardos_Inst_weight_nonneg
public import Theorems.hex_e6.hex_b6.Thm_MoserTardos_Pseudorandom_pProb_congr
public import Theorems.hex_c0.hex_be.Thm_MoserTardos_Pseudorandom_pProb_eq_pE
public import Theorems.hex_fb.hex_c3.Thm_MoserTardos_Pseudorandom_pProb_nonneg
public import Theorems.hex_9d.hex_0d.Thm_MoserTardos_pProb_comp_injective
public import Theorems.hex_6b.hex_f2.Thm_MoserTardos_pProb_forall_of_disjoint


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution [Fintype ι] [Fintype α] {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) (L : ℕ)
    {d : ℕ} {j : Fin n} (τ : I.Tr d j) :
    pProb (tableLaw P L) (I.Check a₀ τ) ≤ I.weight (fun k => pProb P (I.ev k)) d j τ := by
  classical
  have hPL := tableLaw_isPMF hP L
  have hw0 : 0 ≤ I.weight (fun k => pProb P (I.ev k)) d j τ :=
    I.weight_nonneg (fun k => _root_.Pseudorandom.pProb_nonneg hP _) d j τ
  by_cases hG : I.Good τ ∧ Multiset.card (I.verts d j τ 0) ≤ L
  swap
  · rw [_root_.Pseudorandom.pProb_eq_pE _ (fun _ => 0) (fun T h => absurd ⟨h.1, h.2.1⟩ hG) (fun _ _ => rfl)]
    simpa [pE] using hw0
  obtain ⟨⟨hnd, hsame⟩, hL⟩ := hG
  set V := I.verts d j τ 0 with hV
  set F := V.toFinset with hF
  have hFL : F.card ≤ L := (Multiset.toFinset_card_le V).trans hL
  have hlt : ∀ v ∈ F, ∀ i, I.idx F v i < L := fun v hv i => (I.idx_lt_card hv i).trans_le hFL
  -- the event at a vertex, and the table entries it reads
  let A : Fin n × ℕ → (ι × Fin L → α) → Prop := fun v T =>
    I.ev v.1 fun i => extend a₀ T i (I.idx F v i)
  let C : Fin n × ℕ → Finset (ι × Fin L) := fun v =>
    univ.filter fun e => e.1 ∈ I.vbl v.1 ∧ (e.2 : ℕ) = I.idx F v e.1
  have hA : ∀ v T T', (∀ e ∈ C v, T e = T' e) → (A v T ↔ A v T') := by
    intro v T T' h
    refine I.dep v.1 _ _ fun i hi => ?_
    unfold extend
    split_ifs with hk
    · exact h _ (mem_filter.2 ⟨mem_univ _, hi, rfl⟩)
    · rfl
  have hC : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → Disjoint (C v) (C w) := by
    intro v hv w hw hne
    refine disjoint_left.2 fun e hev hew => ?_
    obtain ⟨-, hiv, hev⟩ := mem_filter.1 hev
    obtain ⟨-, hiw, hew⟩ := mem_filter.1 hew
    rcases lt_trichotomy v.2 w.2 with h | h | h
    · have := I.idx_lt_idx hw h hiw
      omega
    · exact hsame v (Multiset.mem_toFinset.1 hv) w (Multiset.mem_toFinset.1 hw) hne h
        (I.mem_nbrIncl_of_mem_vbl hiv hiw)
    · have := I.idx_lt_idx hv h hiv
      omega
  have hcheck : ∀ T, I.Check a₀ τ T ↔ ∀ v ∈ F, A v T := by
    intro T
    refine ⟨fun h v hv => h.2.2 v (Multiset.mem_toFinset.1 hv), fun h =>
      ⟨⟨hnd, hsame⟩, hL, fun v hv => h v (Multiset.mem_toFinset.2 hv)⟩⟩
  rw [_root_.Pseudorandom.pProb_congr hcheck, pProb_forall_of_disjoint hPL F C hC A hA,
    I.weight_eq_prod _ d j τ 0, ← hV, Finset.prod_eq_multiset_prod, hF, Multiset.toFinset_val,
    hnd.dedup]
  refine le_of_eq (congrArg Multiset.prod (Multiset.map_congr rfl fun v hv => ?_))
  have hvF : v ∈ F := Multiset.mem_toFinset.2 hv
  let g : ι → ι × Fin L := fun i => (i, ⟨I.idx F v i, hlt v hvF i⟩)
  have hg : Function.Injective g := fun i i' h => congrArg Prod.fst h
  have hAg : ∀ T, A v T ↔ I.ev v.1 (T ∘ g) := by
    intro T
    refine I.dep v.1 _ _ fun i _ => ?_
    simp only [extend, Function.comp_apply, g, dif_pos (hlt v hvF i)]
  rw [_root_.Pseudorandom.pProb_congr hAg, pProb_comp_injective hPL g hg]
  rfl
end MoserTardos.Inst
