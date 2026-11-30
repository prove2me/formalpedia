-- Prove2me | Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
-- name    : Scott1982_Fixpoint
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:20:04.82914+00:00
-- url     : https://prove2.me/theorems/bbd14ea6-fc0e-43d6-bff3-929b8121f018
-- title:
--   Fixpoint
-- statement:
--   Definitions and structural lemmas for Fixpoint, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Theorems.hex_56.hex_0d.Thm_Scott1982_Constructive_funion_subset_iff
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_d4.hex_66.Thm_Scott1982_Constructive_subset_funion_left
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii
import Theorems.hex_18.hex_0f.Thm_Scott1982_InfoSys_proposition_2_3_iv
import Theorems.hex_48.hex_1a.Thm_Scott1982_InfoSys_proposition_2_3_v
import Theorems.hex_75.hex_50.Thm_Scott1982_InfoSys_proposition_2_3_vi
attribute [local simp] Scott1982.Constructive.mem_funion


set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
def FixChain (w : Finset (FunToken A A)) : Nat → Finset α → Prop
  | 0, v => v = ∅
  | n + 1, v =>
      ∃ u : Finset α, FixChain w n u ∧
        ∃ (hu : u ∈ A.Con) (hv : v ∈ A.Con),
          FunEnt A A w (mkFunToken A A u v hu hv)
def FixReach (w : Finset (FunToken A A)) (v : Finset α) : Prop :=
  ∃ n, FixChain A w n v
theorem fixChain_empty (w : Finset (FunToken A A)) : FixChain A w 0 ∅ :=
  rfl
theorem fixChain_con {w : Finset (FunToken A A)} {n : Nat} {v : Finset α}
    (h : FixChain A w n v) : v ∈ A.Con := by
  match n with
  | 0 =>
    rw [h]
    exact A.con_empty
  | n + 1 =>
    obtain ⟨_, _, _, hv, _⟩ := h
    exact hv
theorem fixReach_con {w : Finset (FunToken A A)} {v : Finset α}
    (h : FixReach A w v) : v ∈ A.Con := by
  obtain ⟨_, hn⟩ := h
  exact fixChain_con A hn
theorem fixReach_empty (w : Finset (FunToken A A)) : FixReach A w ∅ :=
  ⟨0, fixChain_empty A w⟩
theorem fixChain_pad_front {w : Finset (FunToken A A)} {n : Nat} {v : Finset α}
    (hw : FunCon A A w) (h : FixChain A w n v) : FixChain A w (n + 1) v := by
  induction n generalizing v with
  | zero =>
    rw [h]
    refine ⟨∅, rfl, A.con_empty, A.con_empty, ?_⟩
    exact (functionSystem A A).ent_bot hw
  | succ n ih =>
    obtain ⟨u, hu, huC, hvC, hEnt⟩ := h
    exact ⟨u, ih hu, huC, hvC, hEnt⟩
theorem fixChain_pad {w : Finset (FunToken A A)} {n k : Nat} {v : Finset α}
    (hw : FunCon A A w) (h : FixChain A w n v) : FixChain A w (n + k) v := by
  induction k with
  | zero => exact h
  | succ k ih => exact fixChain_pad_front A hw ih
theorem funEnt_union_step {w : Finset (FunToken A A)}
    {u u' v v' : Finset α}
    (hw : FunCon A A w) (hu : u ∈ A.Con) (hu' : u' ∈ A.Con)
    (hv : v ∈ A.Con) (hv' : v' ∈ A.Con)
    (hEnt : FunEnt A A w (mkFunToken A A u v hu hv))
    (hEnt' : FunEnt A A w (mkFunToken A A u' v' hu' hv'))
    (huU : u ∪' u' ∈ A.Con) :
    ∃ hvU : v ∪' v' ∈ A.Con,
      FunEnt A A w (mkFunToken A A (u ∪' u') (v ∪' v') huU hvU) := by
  obtain ⟨_, s1, hs1, hIn1, hOut1⟩ := hEnt
  obtain ⟨_, s2, hs2, hIn2, hOut2⟩ := hEnt'
  have hsub : s1 ∪' s2 ⊆ w := funion_subset_iff.mpr ⟨hs1, hs2⟩
  have hin : funInputUnion A A (s1 ∪' s2) ∈ A.Con := by
    rw [funInputUnion_funion]
    have hEntU : A.EntSet (u ∪' u')
        (funInputUnion A A s1 ∪' funInputUnion A A s2) :=
      proposition_2_3_vi A
        (proposition_2_3_v A hu huU (subset_funion_left _ _)
          (entSet_inputUnion_of_ent A A hIn1) (Finset.Subset.refl _))
        (proposition_2_3_v A hu' huU (subset_funion_right _ _)
          (entSet_inputUnion_of_ent A A hIn2) (Finset.Subset.refl _))
    exact A.con_subset (proposition_2_3_ii A huU hEntU) (subset_funion_right _ _)
  have hout : funOutputUnion A A s1 ∪' funOutputUnion A A s2 ∈ A.Con := by
    have := hw _ hsub hin
    rwa [funOutputUnion_funion] at this
  have hvU : v ∪' v' ∈ A.Con := by
    have hEntO : A.EntSet (funOutputUnion A A s1 ∪' funOutputUnion A A s2) (v ∪' v') :=
      proposition_2_3_vi A
        (proposition_2_3_v A
          (A.con_subset hout (subset_funion_left _ _)) hout
          (subset_funion_left _ _) hOut1 (Finset.Subset.refl _))
        (proposition_2_3_v A
          (A.con_subset hout (subset_funion_right _ _)) hout
          (subset_funion_right _ _) hOut2 (Finset.Subset.refl _))
    exact A.con_subset (proposition_2_3_ii A hout hEntO) (subset_funion_right _ _)
  refine ⟨hvU, hw, s1 ∪' s2, hsub, ?_, ?_⟩
  · intro q hq
    rcases mem_funion.mp hq with hq | hq
    · exact proposition_2_3_v A hu huU (subset_funion_left _ _) (hIn1 q hq)
        (Finset.Subset.refl _)
    · exact proposition_2_3_v A hu' huU (subset_funion_right _ _) (hIn2 q hq)
        (Finset.Subset.refl _)
  · rw [funOutputUnion_funion]
    exact proposition_2_3_vi A
      (proposition_2_3_v A
        (A.con_subset hout (subset_funion_left _ _)) hout
        (subset_funion_left _ _) hOut1 (Finset.Subset.refl _))
      (proposition_2_3_v A
        (A.con_subset hout (subset_funion_right _ _)) hout
        (subset_funion_right _ _) hOut2 (Finset.Subset.refl _))
theorem fixChain_union {w : Finset (FunToken A A)} {n : Nat} {v v' : Finset α}
    (hw : FunCon A A w) (h : FixChain A w n v) (h' : FixChain A w n v') :
    FixChain A w n (v ∪' v') := by
  induction n generalizing v v' with
  | zero =>
    rw [h, h']
    rfl
  | succ n ih =>
    obtain ⟨u, hu, huC, hvC, hEnt⟩ := h
    obtain ⟨u', hu', huC', hvC', hEnt'⟩ := h'
    have huU : u ∪' u' ∈ A.Con := fixChain_con A (ih hu hu')
    obtain ⟨hvU, hEntU⟩ := funEnt_union_step A hw huC huC' hvC hvC' hEnt hEnt' huU
    exact ⟨u ∪' u', ih hu hu', huU, hvU, hEntU⟩
theorem fixReach_union {w : Finset (FunToken A A)} {v v' : Finset α}
    (hw : FunCon A A w) (h : FixReach A w v) (h' : FixReach A w v') :
    FixReach A w (v ∪' v') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  have hn' : FixChain A w (n + m) v := fixChain_pad A hw hn
  have hm' : FixChain A w (m + n) v' := fixChain_pad A hw hm
  have hm'' : FixChain A w (n + m) v' := by rwa [Nat.add_comm] at hm'
  exact ⟨n + m, fixChain_union A hw hn' hm''⟩
theorem fixChain_mono_w {w w' : Finset (FunToken A A)} {n : Nat} {v : Finset α}
    (hw : FunCon A A w) (hw' : FunCon A A w') (h : FixChain A w n v)
    (hEntw : (functionSystem A A).EntSet w' w) : FixChain A w' n v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u, hu, huC, hvC, hEnt⟩ := h
    refine ⟨u, ih hu, huC, hvC, ?_⟩
    exact (functionSystem A A).ent_trans hw' hw hEntw hEnt
theorem fixReach_mono_w {w w' : Finset (FunToken A A)} {v : Finset α}
    (hw : FunCon A A w) (hw' : FunCon A A w') (h : FixReach A w v)
    (hEntw : (functionSystem A A).EntSet w' w) : FixReach A w' v := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fixChain_mono_w A hw hw' hn hEntw⟩
namespace ApproximableMap
def fixMap : ApproximableMap (functionSystem A A) A where
  rel w v :=
    w ∈ (functionSystem A A).Con ∧ v ∈ A.Con ∧
      ∃ v0, FixReach A w v0 ∧ A.EntSet v0 v
  rel_dom h := h.1
  rel_cod h := h.2.1
  empty_rel :=
    ⟨(functionSystem A A).con_empty, A.con_empty, ∅, fixReach_empty A _, A.entSet_empty ∅⟩
  union_right := by
    rintro w v v' ⟨hw, hv, v0, hv0, hEnt0⟩ ⟨_, hv', v0', hv0', hEnt0'⟩
    have hv0C := fixReach_con A hv0
    have hv0'C := fixReach_con A hv0'
    have hUreach : FixReach A w (v0 ∪' v0') := fixReach_union A hw hv0 hv0'
    have hv0U := fixReach_con A hUreach
    have hEntU : A.EntSet (v0 ∪' v0') (v ∪' v') :=
      proposition_2_3_vi A
        (proposition_2_3_v A hv0C hv0U (subset_funion_left _ _) hEnt0 (Finset.Subset.refl _))
        (proposition_2_3_v A hv0'C hv0U (subset_funion_right _ _) hEnt0' (Finset.Subset.refl _))
    refine ⟨hw, ?_, v0 ∪' v0', hUreach, hEntU⟩
    exact A.con_subset (proposition_2_3_ii A hv0U hEntU) (subset_funion_right _ _)
  mono := by
    rintro w w' v v' ⟨hw, hv, v0, hv0, hEnt0⟩ hEntw hEntv hw' hv'
    refine ⟨hw', hv', v0, fixReach_mono_w A hw hw' hv0 hEntw, ?_⟩
    exact proposition_2_3_iv A (fixReach_con A hv0) hv hEnt0 hEntv
def fixElement (f : ApproximableMap A A) : A.Element :=
  (fixMap A).toElement (approxMap_toElement A A f)
end ApproximableMap
end InfoSys
end Scott1982


