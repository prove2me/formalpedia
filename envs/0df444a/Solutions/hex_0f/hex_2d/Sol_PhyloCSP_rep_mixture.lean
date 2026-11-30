-- Prove2me | solution 1 for PhyloCSP.rep_mixture
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:16.974726+00:00
-- url     : https://prove2.me/submissions/f586b49d-7105-446a-8993-bacb9c651c6e

import Mathlib
import Definitions.hex_25.hex_2d.Def_PhyloCSP_psiRel
import Definitions.hex_6a.hex_72.Def_PhyloCSP_ruleZ
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Theorems.hex_42.hex_1b.Thm_PhyloCSP_invariant_extension
import Theorems.hex_12.hex_f2.Thm_PhyloCSP_rep_invariant
import Theorems.hex_6b.hex_7b.Thm_PhyloCSP_lemma_10_1
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4
import Theorems.hex_96.hex_bc.Thm_PhyloCSP_sampledOrder_invariant

set_option autoImplicit false

open MeasureTheory


namespace PhyloCSP.RMAux
open PhyloCSP

lemma sd_ne {A B : Finset ℚ} (h : A ≠ B) : (symmDiff A B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h'
  exact h (symmDiff_eq_bot.mp h')

/-- first difference -/
noncomputable def fdq (A B : Finset ℚ) (h : A ≠ B) : ℚ := (symmDiff A B).min' (sd_ne h)

lemma fdq_mem {A B : Finset ℚ} (h : A ≠ B) : fdq A B h ∈ symmDiff A B := Finset.min'_mem _ _

lemma fdq_le {A B : Finset ℚ} (h : A ≠ B) {q : ℚ} (hq : q ∈ symmDiff A B) : fdq A B h ≤ q :=
  Finset.min'_le _ _ hq

lemma agree_lt {A B : Finset ℚ} (h : A ≠ B) {q : ℚ} (hq : q < fdq A B h) : q ∈ A ↔ q ∈ B := by
  by_contra hc
  have : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  exact absurd (fdq_le h this) (not_le.mpr hq)

lemma fdq_iff {A B : Finset ℚ} (h : A ≠ B) : (fdq A B h ∈ A ↔ ¬ fdq A B h ∈ B) := by
  have := fdq_mem h
  rw [Finset.mem_symmDiff] at this
  tauto

lemma fdq_eq_of {A B : Finset ℚ} (h : A ≠ B) (r : ℚ) (hr : r ∈ symmDiff A B)
    (hlt : ∀ q < r, (q ∈ A ↔ q ∈ B)) : fdq A B h = r := by
  apply le_antisymm (fdq_le h hr)
  by_contra hc
  push Not at hc
  have h2 := hlt _ hc
  have h3 := fdq_mem h
  rw [Finset.mem_symmDiff] at h3
  tauto

lemma fdq_comm {A B : Finset ℚ} (h : A ≠ B) : fdq B A (Ne.symm h) = fdq A B h := by
  unfold fdq; congr 1; exact symmDiff_comm _ _

lemma leafJoin_eq {A B : Finset ℚ} (h : A ≠ B) :
    leafJoin A B = ((fdq A B h : WithTop ℚ), A.filter (fun a => a < fdq A B h)) := by
  unfold leafJoin
  have : (symmDiff A B).min = (fdq A B h : WithTop ℚ) := by
    unfold fdq; rw [Finset.coe_min']
  rw [this]
  simp only [WithTop.coe_lt_coe]

/-- G1: cluster of `a, b` in the Fraïssé tree = leaves agreeing with `a` below the first difference. -/
lemma mem_cluster_iff {a b : Finset ℚ} (h : a ≠ b) (z : Finset ℚ) :
    z ∈ clusterSet fraisseRel a b ↔ ∀ q < fdq a b h, (q ∈ z ↔ q ∈ a) := by
  constructor
  · intro hz
    rcases hz with rfl | rfl | hz
    · intro q _; exact Iff.rfl
    · intro q hq; exact (agree_lt h hq).symm
    · by_contra hc
      push Not at hc
      obtain ⟨q, hq, hqz⟩ := hc
      have hza : z ≠ a := by
        intro e; rw [e] at hqz; tauto
      set σ := fdq z a hza with hσ
      have hσq : σ ≤ q := fdq_le hza (by rw [Finset.mem_symmDiff]; tauto)
      have hσρ : σ < fdq a b h := lt_of_le_of_lt hσq hq
      have hab := agree_lt h hσρ
      have hσmem := fdq_mem hza
      rw [← hσ, Finset.mem_symmDiff] at hσmem
      have hzb : z ≠ b := by
        intro e; rw [e] at hσmem; tauto
      have hσb : fdq z b hzb = σ := by
        apply fdq_eq_of
        · rw [Finset.mem_symmDiff]; tauto
        · intro t ht
          have h1 := agree_lt hza (show t < fdq z a hza from ht)
          have h2 := agree_lt h (lt_trans ht hσρ)
          tauto
      have : fraisseRel z a b = true := by
        unfold fraisseRel
        simp only [decide_eq_true_eq]
        refine ⟨hza, hzb, h, ?_, ?_⟩
        · unfold VtxLt
          rw [leafJoin_eq h, leafJoin_eq hza]
          refine ⟨by simpa using hσρ, ?_⟩
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hta, htρ⟩, htσ⟩
            simp only [WithTop.coe_lt_coe] at htσ
            exact ⟨(agree_lt hza htσ).mpr hta, htσ⟩
          · rintro ⟨htz, htσ⟩
            refine ⟨⟨(agree_lt hza htσ).mp htz, lt_trans htσ hσρ⟩, ?_⟩
            simpa using htσ
        · rw [leafJoin_eq hza, leafJoin_eq hzb, hσb]
      rw [hz] at this; exact absurd this (by simp)
  · intro hag
    by_cases hza : z = a
    · exact Or.inl hza
    by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    right; right
    unfold fraisseRel
    simp only [decide_eq_false_iff_not]
    rintro ⟨_, _, _, hlt, _⟩
    unfold VtxLt at hlt
    have hza' : z ≠ a := hza
    rw [leafJoin_eq h, leafJoin_eq hza'] at hlt
    have h1 : fdq z a hza' < fdq a b h := by simpa using hlt.1
    have h2 := (hag _ h1)
    have h3 := fdq_mem hza'
    rw [Finset.mem_symmDiff] at h3
    tauto

lemma mem_cluster_iff' {a b : Finset ℚ} (h : a ≠ b) (z : Finset ℚ) :
    z ∈ clusterSet fraisseRel a b ↔
      z.filter (fun q : ℚ => (q : WithTop ℚ) < (leafJoin a b).1) = (leafJoin a b).2 := by
  rw [mem_cluster_iff h, leafJoin_eq h]
  simp only [WithTop.coe_lt_coe]
  constructor
  · intro H; ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(H t h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(H t h2).mpr h1, h2⟩
  · intro H q hq
    have := congrArg (fun s : Finset ℚ => q ∈ s) H
    simp only [Finset.mem_filter, eq_iff_iff] at this
    tauto

/-- G2 -/
lemma leafJoin_eq_of_mem {a b a' b' : Finset ℚ} (h : a ≠ b) (h' : a' ≠ b')
    (ha' : a' ∈ clusterSet fraisseRel a b) (hb' : b' ∈ clusterSet fraisseRel a b)
    (ha : a ∈ clusterSet fraisseRel a' b') (hb : b ∈ clusterSet fraisseRel a' b') :
    leafJoin a b = leafJoin a' b' := by
  rw [mem_cluster_iff h] at ha' hb'
  rw [mem_cluster_iff h'] at ha hb
  have key : ∀ {a b a' b' : Finset ℚ} (h : a ≠ b) (h' : a' ≠ b'),
      (∀ q < fdq a b h, (q ∈ a' ↔ q ∈ a)) →
      (∀ q < fdq a b h, (q ∈ b' ↔ q ∈ a)) →
      fdq a b h ≤ fdq a' b' h' := by
    intro a b a' b' h h' H1 H2
    by_contra hc
    push Not at hc
    have := fdq_mem h'
    rw [Finset.mem_symmDiff] at this
    have := H1 _ hc; have := H2 _ hc
    tauto
  have e : fdq a b h = fdq a' b' h' := le_antisymm (key h h' ha' hb') (key h' h ha hb)
  rw [leafJoin_eq h, leafJoin_eq h', e]
  congr 1
  ext t; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(ha t h2).mp h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(ha t h2).mpr h1, h2⟩

/-- G3 -/
lemma fraisse_bam {a b m : Finset ℚ} (h : a ≠ b) (hbm : b ≠ m) (ham : a ≠ m)
    (hm : m ∈ clusterSet fraisseRel a b) :
    fraisseRel b a m = true ↔ (fdq a b h ∈ a ↔ fdq a b h ∈ m) := by
  rw [mem_cluster_iff h] at hm
  have hba : b ≠ a := Ne.symm h
  have hbm' : b ≠ m := hbm
  have ham' : a ≠ m := ham
  have hρ := fdq_iff h
  unfold fraisseRel
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, _, he⟩
    rw [leafJoin_eq hba, leafJoin_eq hbm', fdq_comm h] at he
    have e1 : fdq a b h = fdq b m hbm' := by
      have := congrArg Prod.fst he; simpa using this
    have := fdq_mem hbm'
    rw [← e1, Finset.mem_symmDiff] at this
    tauto
  · intro hiff
    have hbmeq : fdq b m hbm' = fdq a b h := by
      apply fdq_eq_of
      · rw [Finset.mem_symmDiff]; tauto
      · intro q hq
        have := agree_lt h hq; have := hm q hq; tauto
    refine ⟨hba, hbm, ham, ?_, ?_⟩
    · unfold VtxLt
      rw [leafJoin_eq ham', leafJoin_eq hba, fdq_comm h]
      have hle : fdq a b h ≤ fdq a m ham' := by
        by_contra hc; push Not at hc
        have := fdq_mem ham'
        rw [Finset.mem_symmDiff] at this
        have := hm _ hc; tauto
      have hne : fdq a b h ≠ fdq a m ham' := by
        intro e
        have := fdq_mem ham'
        rw [← e, Finset.mem_symmDiff] at this
        tauto
      have hlt := lt_of_le_of_ne hle hne
      refine ⟨by simpa using hlt, ?_⟩
      ext t; simp only [Finset.mem_filter, WithTop.coe_lt_coe]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨(agree_lt h h3).mp h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨(agree_lt h h3).mpr h1, lt_trans h3 hlt⟩, h3⟩
    · rw [leafJoin_eq hba, leafJoin_eq hbm', fdq_comm h, hbmeq]

end PhyloCSP.RMAux



namespace PhyloCSP.RMAux
open PhyloCSP

lemma memZ' {a b : Z} (h : a ≠ b) (z : Z) : z ∈ clusterSet fraisseRel a b ↔
    (zSet z).filter (fun q : ℚ => (q : WithTop ℚ) < (leafJoin (zSet a) (zSet b)).1) =
      (leafJoin (zSet a) (zSet b)).2 := mem_cluster_iff' h z

lemma ljZ {a b a' b' : Z} (h : a ≠ b) (h' : a' ≠ b')
    (ha' : a' ∈ clusterSet fraisseRel a b) (hb' : b' ∈ clusterSet fraisseRel a b)
    (ha : a ∈ clusterSet fraisseRel a' b') (hb : b ∈ clusterSet fraisseRel a' b') :
    leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') := leafJoin_eq_of_mem h h' ha' hb' ha hb

lemma bamZ {a b m : Z} (h : a ≠ b) (hbm : b ≠ m) (ham : a ≠ m)
    (hm : m ∈ clusterSet fraisseRel a b) :
    fraisseRel b a m = true ↔ (fdq (zSet a) (zSet b) h ∈ zSet a ↔ fdq (zSet a) (zSet b) h ∈ zSet m) :=
  fraisse_bam h hbm ham hm

section
variable {X : Type} [Fintype X] [LinearOrder X] (T : Pattern X) (x : X ↪ Z)

lemma mem_clusterOf_iff (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) (a b z : X) :
    z ∈ clusterOf T.1 a b ↔ x z ∈ clusterSet fraisseRel (x a) (x b) := by
  simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, clusterSet,
    Set.mem_ofPred_eq, hT, x.injective.eq_iff]

noncomputable def vtxOf (K : IntNode T.1) : Vtx :=
  leafJoin (zSet (x K.2.choose)) (zSet (x K.2.choose_spec.choose))

lemma vtxOf_eq (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) (K : IntNode T.1)
    {a b : X} (hab : a ≠ b) (hK : K.1 = clusterOf T.1 a b) :
    vtxOf T x K = leafJoin (zSet (x a)) (zSet (x b)) := by
  have key : ∀ a0 b0 : X, a0 ≠ b0 → K.1 = clusterOf T.1 a0 b0 →
      leafJoin (zSet (x a0)) (zSet (x b0)) = leafJoin (zSet (x a)) (zSet (x b)) := by
    intro a0 b0 h0 hK0
    have e : clusterOf T.1 a0 b0 = clusterOf T.1 a b := hK0.symm.trans hK
    apply ljZ (fun e => h0 (x.injective e)) (fun e => hab (x.injective e))
    · exact (mem_clusterOf_iff T x hT _ _ _).mp (by rw [e]; exact mem_clusterOf_left _ _ _)
    · exact (mem_clusterOf_iff T x hT _ _ _).mp (by rw [e]; simp [clusterOf])
    · exact (mem_clusterOf_iff T x hT _ _ _).mp (by rw [← e]; exact mem_clusterOf_left _ _ _)
    · exact (mem_clusterOf_iff T x hT _ _ _).mp (by rw [← e]; simp [clusterOf])
  obtain ⟨h0, hK0⟩ := K.2.choose_spec.choose_spec
  exact key _ _ h0 hK0

lemma vtxOf_inj (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) :
    Function.Injective (vtxOf T x) := by
  intro K K' he
  obtain ⟨h0, hK0⟩ := K.2.choose_spec.choose_spec
  obtain ⟨h1, hK1⟩ := K'.2.choose_spec.choose_spec
  rw [vtxOf_eq T x hT K h0 hK0, vtxOf_eq T x hT K' h1 hK1] at he
  apply Subtype.ext
  rw [hK0, hK1]
  ext z
  rw [mem_clusterOf_iff T x hT, mem_clusterOf_iff T x hT,
    memZ' (fun e => h0 (x.injective e)), memZ' (fun e => h1 (x.injective e))]
  rw [he]

open Classical in
noncomputable def flipOf (K : IntNode T.1) : Bool :=
  if h : K.1.Nonempty then
    decide (∃ q : ℚ, (q : WithTop ℚ) = (vtxOf T x K).1 ∧ q ∈ zSet (x (K.1.min' h)))
  else false

open Classical in
lemma flipOf_eq (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) {a b : X}
    (hab : a ≠ b) :
    flipOf T x ⟨clusterOf T.1 a b, a, b, hab, rfl⟩ =
      decide (fdq (zSet (x a)) (zSet (x b)) (fun e => hab (x.injective e)) ∈
        zSet (x ((clusterOf T.1 a b).min' ⟨a, mem_clusterOf_left _ _ _⟩))) := by
  unfold flipOf
  have hne : (clusterOf T.1 a b).Nonempty := ⟨a, mem_clusterOf_left _ _ _⟩
  rw [dif_pos hne]
  apply decide_eq_decide.mpr
  rw [vtxOf_eq T x hT _ hab rfl,
    leafJoin_eq (A := zSet (x a)) (B := zSet (x b)) (fun e => hab (x.injective e))]
  simp only [WithTop.coe_inj]
  constructor
  · rintro ⟨q, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩

lemma onMinSide_iff (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c)) {a b : X}
    (hab : a ≠ b) :
    OnMinSide T.1 a b ↔
      (fdq (zSet (x a)) (zSet (x b)) (fun e => hab (x.injective e)) ∈ zSet (x a) ↔
        fdq (zSet (x a)) (zSet (x b)) (fun e => hab (x.injective e)) ∈
          zSet (x ((clusterOf T.1 a b).min' ⟨a, mem_clusterOf_left _ _ _⟩))) := by
  have hx : zSet (x a) ≠ zSet (x b) := fun e => hab (x.injective e)
  set m := (clusterOf T.1 a b).min' ⟨a, mem_clusterOf_left _ _ _⟩ with hm
  have hmK : m ∈ clusterOf T.1 a b := Finset.min'_mem _ _
  unfold OnMinSide
  rw [← hm]
  by_cases ham : a = m
  · rw [← ham]; simp
  by_cases hbm : b = m
  · have := fdq_iff hx
    rw [← hbm]
    simp only [ham, false_or, ne_eq, not_true_eq_false, false_and, false_iff]
    tauto
  simp only [ham, hbm, false_or, ne_eq, not_false_eq_true, true_and]
  rw [hT]
  exact bamZ (fun e => hab (x.injective e)) (fun e => hbm (x.injective e)) (fun e => ham (x.injective e))
    ((mem_clusterOf_iff T x hT a b m).mp hmK)

noncomputable def sOf (Rs : Vtx → ℕ × ℕ → Bool) (K : IntNode T.1) (i : ℕ × ℕ) : Bool :=
  xor (Rs (vtxOf T x K) i) (flipOf T x K)

lemma boolkey (p q w : Prop) (r : Bool) [Decidable w] (h1 : p ↔ ¬ q) :
    ((q ↔ r = true) ↔ ((p ↔ w) ↔ (xor r (decide w)) = true)) := by
  cases r <;> by_cases hw : w <;> simp [hw] <;> tauto

lemma catBefore_iff {a b : X} (hab : a ≠ b) (s : IntNode T.1 → Bool) :
    CatBefore T.1 s a b ↔ (OnMinSide T.1 a b ↔ s ⟨clusterOf T.1 a b, a, b, hab, rfl⟩ = true) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hab, h⟩⟩

lemma ruleZ_iff (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c))
    (U : Z → ℕ → ℝ × ℕ) (Rs : Vtx → ℕ × ℕ → Bool) (j : ℕ) {a b : X} (hab : a ≠ b) :
    ruleZ U Rs j (x a) (x b) ↔ ruleLt T.1 (fun c => U (x c)) (sOf T x Rs) j a b := by
  have hx : zSet (x a) ≠ zSet (x b) := fun e => hab (x.injective e)
  unfold ruleZ ruleLt
  apply or_congr Iff.rfl
  apply and_congr_right
  intro _
  rw [catBefore_iff T hab]
  unfold sOf
  rw [flipOf_eq T x hT hab, vtxOf_eq T x hT _ hab rfl, onMinSide_iff T x hT hab]
  have key := boolkey (fdq (zSet (x a)) (zSet (x b)) hx ∈ zSet (x a))
    (fdq (zSet (x a)) (zSet (x b)) hx ∈ zSet (x b))
    (fdq (zSet (x a)) (zSet (x b)) hx ∈
      zSet (x ((clusterOf T.1 a b).min' ⟨a, mem_clusterOf_left _ _ _⟩)))
    (Rs (leafJoin (zSet (x a)) (zSet (x b))) (j, (U (x a) j).2)) (fdq_iff hx)
  constructor
  · rintro ⟨_, h⟩
    exact key.mp h
  · intro h
    exact ⟨sd_ne hx, key.mpr h⟩

lemma psiRel_iff (hT : ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c))
    (U : Z → ℕ → ℝ × ℕ) (Rs : Vtx → ℕ × ℕ → Bool) (a b c : X) :
    psiRel T.1 (fun c => U (x c)) (sOf T x Rs) a b c ↔
      (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
        ∀ j, ¬ Between (fun u v => ruleZ U Rs j u v) (x a) (x b) (x c)) := by
  unfold psiRel
  simp only [ne_eq, x.injective.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, H⟩
    refine ⟨h1, h2, h3, fun j => ?_⟩
    have := H j
    unfold Between at *
    beta_reduce at *
    rw [ruleZ_iff T x hT U Rs j (Ne.symm h1), ruleZ_iff T x hT U Rs j h2,
      ruleZ_iff T x hT U Rs j (Ne.symm h2), ruleZ_iff T x hT U Rs j h1]
    exact this
  · rintro ⟨h1, h2, h3, H⟩
    refine ⟨h1, h2, h3, fun j => ?_⟩
    have := H j
    unfold Between at *
    beta_reduce at *
    rw [ruleZ_iff T x hT U Rs j (Ne.symm h1), ruleZ_iff T x hT U Rs j h2,
      ruleZ_iff T x hT U Rs j (Ne.symm h2), ruleZ_iff T x hT U Rs j h1] at this
    exact this

end
end PhyloCSP.RMAux




namespace PhyloCSP.RMAux
open PhyloCSP Set

section Joint
variable {ι κ : Type} [Fintype ι] [Fintype κ] {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

noncomputable def kprod (α : Measure E) (ν : Measure F) : Measure ((ι → E) × (κ → F)) :=
  (Measure.pi fun _ : ι => α).prod (Measure.pi fun _ : κ => ν)

instance kprod_prob (α : Measure E) (ν : Measure F) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (kprod (ι := ι) (κ := κ) α ν) := by
  unfold kprod; infer_instance

def boxC (ι E : Type) [MeasurableSpace E] : Set (Set (ι → E)) :=
  pi univ '' pi univ fun _ : ι => {s : Set E | MeasurableSet s}

def rectC (ι κ E F : Type) [MeasurableSpace E] [MeasurableSpace F] :
    Set (Set ((ι → E) × (κ → F))) :=
  image2 (· ×ˢ ·) (boxC ι E) (boxC κ F)

lemma boxC_span (ι E : Type) [MeasurableSpace E] : IsCountablySpanning (boxC ι E) :=
  ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩, iUnion_const univ⟩

lemma rectC_gen : (inferInstance : MeasurableSpace ((ι → E) × (κ → F))) =
    MeasurableSpace.generateFrom (rectC ι κ E F) := by
  unfold rectC
  rw [← generateFrom_prod_eq (boxC_span ι E) (boxC_span κ F)]
  unfold boxC
  rw [generateFrom_pi, generateFrom_pi]

lemma rectC_pi : IsPiSystem (rectC ι κ E F) :=
  IsPiSystem.prod isPiSystem_pi isPiSystem_pi

lemma kprod_rect (α : Measure E) (ν : Measure F) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] (A : ι → Set E) (B : κ → Set F) :
    kprod α ν (pi univ A ×ˢ pi univ B) = (∏ i, α (A i)) * ∏ k, ν (B k) := by
  unfold kprod
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]

lemma kprod_meas {Ω : Type} [MeasurableSpace Ω] (α : Ω → Measure E) (ν : Ω → Measure F)
    (hα : Measurable α) (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (α ω)]
    [∀ ω, IsProbabilityMeasure (ν ω)] :
    Measurable (fun ω => kprod (ι := ι) (κ := κ) (α ω) (ν ω)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable fun ω => kprod (ι := ι) (κ := κ) (α ω) (ν ω) s)
    rectC_gen rectC_pi ?_ ?_ ?_ ?_ s hs
  · simp
  · intro t ht
    obtain ⟨u, ⟨A, hA, rfl⟩, v, ⟨B, hB, rfl⟩, rfl⟩ := ht
    simp_rw [kprod_rect]
    refine Measurable.mul ?_ ?_
    · exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hA i (mem_univ i))).comp hα)
    · exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hB i (mem_univ i))).comp hν)
  · intro t htm ih
    simp_rw [prob_compl_eq_one_sub htm]
    exact measurable_const.sub ih
  · intro f hd hfm ih
    simp_rw [measure_iUnion hd hfm]
    exact Measurable.ennreal_tsum ih

lemma joint_map {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : Ω → Measure E) (ν : Ω → Measure F)
    (hα : Measurable α) (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (α ω)]
    [∀ ω, IsProbabilityMeasure (ν ω)] (u : Ω → ι → E) (r : Ω → κ → F)
    (hu : Measurable u) (hr : Measurable r)
    (hjoint : ∀ (A : ι → Set E) (B : κ → Set F), (∀ i, MeasurableSet (A i)) →
      (∀ k, MeasurableSet (B k)) →
      P {ω | (∀ i, u ω i ∈ A i) ∧ ∀ k, r ω k ∈ B k} =
        ∫⁻ ω, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P) :
    P.map (fun ω => (u ω, r ω)) = P.bind (fun ω => kprod (ι := ι) (κ := κ) (α ω) (ν ω)) := by
  have hm : Measurable (fun ω => (u ω, r ω)) := hu.prodMk hr
  have hk := kprod_meas (ι := ι) (κ := κ) α ν hα hν
  haveI : IsProbabilityMeasure (P.bind (fun ω => kprod (ι := ι) (κ := κ) (α ω) (ν ω))) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hk.aemeasurable]
    simp
  haveI : IsProbabilityMeasure (P.map (fun ω => (u ω, r ω))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ext_of_generate_finite (rectC ι κ E F) rectC_gen rectC_pi ?_
    (by rw [measure_univ, measure_univ])
  rintro t ⟨u', ⟨A, hA, rfl⟩, v', ⟨B, hB, rfl⟩, rfl⟩
  have hmeas : MeasurableSet (pi univ A ×ˢ pi univ B) :=
    (MeasurableSet.univ_pi (fun i => hA i (mem_univ i))).prod
      (MeasurableSet.univ_pi (fun i => hB i (mem_univ i)))
  rw [Measure.map_apply hm hmeas, Measure.bind_apply hmeas hk.aemeasurable]
  simp_rw [kprod_rect]
  rw [← hjoint A B (fun i => hA i (mem_univ i)) (fun k => hB k (mem_univ k))]
  congr 1
  ext ω; simp

end Joint

section Flip
variable {κ : Type} [Fintype κ]

lemma flip_pi (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ν.map (fun s i => !s i) = ν) (fl : κ → Bool) :
    (Measure.pi fun _ : κ => ν).map (fun s k i => xor (s k i) (fl k)) =
      Measure.pi fun _ : κ => ν := by
  have hf : ∀ k, Measurable (fun (t : ℕ × ℕ → Bool) i => xor (t i) (fl k)) := fun k =>
    measurable_pi_lambda _ (fun i => (measurable_of_countable (fun c : Bool => xor c (fl k))).comp
      (measurable_pi_apply i))
  have hmap : ∀ k, ν.map (fun (t : ℕ × ℕ → Bool) i => xor (t i) (fl k)) = ν := by
    intro k
    cases h : fl k
    · simp only [Bool.xor_false]; exact Measure.map_id
    · simp only [Bool.xor_true]; exact hν
  haveI : ∀ k, SigmaFinite (ν.map (fun (t : ℕ × ℕ → Bool) i => xor (t i) (fl k))) := fun k => by
    rw [hmap k]; infer_instance
  rw [Measure.pi_map_pi (fun k => (hf k).aemeasurable)]
  simp_rw [hmap]

lemma flip_kprod {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (α : Measure E)
    [IsProbabilityMeasure α] (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ν.map (fun s i => !s i) = ν) (fl : κ → Bool) :
    (kprod (ι := ι) (κ := κ) α ν).map (fun us => (us.1, fun k i => xor (us.2 k i) (fl k))) =
      kprod α ν := by
  have hg : Measurable (fun (s : κ → ℕ × ℕ → Bool) k i => xor (s k i) (fl k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun i =>
      (measurable_of_countable (fun c : Bool => xor c (fl k))).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply k))))
  unfold kprod
  have := Measure.map_prod_map (Measure.pi fun _ : ι => α) (Measure.pi fun _ : κ => ν)
    measurable_id hg
  rw [Measure.map_id, flip_pi ν hν fl] at this
  exact this.symm

end Flip

section MeasSets

lemma meas_tree : MeasurableSet {D : Z → Z → Z → Bool | IsTreeRel D} := by
  have hc : ∀ x y z : Z, Measurable (fun D : Z → Z → Z → Bool => D x y z = true) := fun x y z =>
    ((measurable_pi_apply z).comp ((measurable_pi_apply y).comp (measurable_pi_apply x))).eq_const _
  have hf : ∀ x y z : Z, Measurable (fun D : Z → Z → Z → Bool => D x y z = false) := fun x y z =>
    ((measurable_pi_apply z).comp ((measurable_pi_apply y).comp (measurable_pi_apply x))).eq_const _
  apply measurableSet_setOfPred.mpr
  unfold IsTreeRel
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
      measurable_const.imp ((hc x y z).iff (hc x z y))
  · exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
      measurable_const.imp (((hc x y z).or ((hc y x z).or (hc z x y))).and
        ((((hc x y z).and (hc y x z)).not).and ((((hc x y z).and (hc z x y)).not).and
          ((hc y x z).and (hc z x y)).not)))
  · exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
      Measurable.forall fun w => measurable_const.imp ((hc x y z).imp ((hc x w z).or (hc w y z)))
  · exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
      measurable_const.imp (hf x y z)

variable {X : Type} [Fintype X] [LinearOrder X] (C : X → X → X → Bool)

lemma meas_ruleLt (j : ℕ) (x y : X) :
    Measurable (fun us : (X → ℕ → ℝ × ℕ) × (IntNode C → ℕ × ℕ → Bool) =>
      ruleLt C us.1 us.2 j x y) := by
  have hx : Measurable (fun us : (X → ℕ → ℝ × ℕ) × (IntNode C → ℕ × ℕ → Bool) => us.1 x j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_fst)
  have hy : Measurable (fun us : (X → ℕ → ℝ × ℕ) × (IntNode C → ℕ × ℕ → Bool) => us.1 y j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_fst)
  unfold ruleLt
  refine Measurable.or ?_ (Measurable.and ?_ ?_)
  · simp_rw [Prod.Lex.toLex_lt_toLex]
    refine Measurable.or ?_ (Measurable.and ?_ ?_)
    · exact measurableSet_setOfPred.mp (measurableSet_lt hx.fst hy.fst)
    · exact measurableSet_setOfPred.mp (measurableSet_eq_fun hx.fst hy.fst)
    · exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 < p.2)).comp (hx.snd.prodMk hy.snd)
  · exact measurableSet_setOfPred.mp (measurableSet_eq_fun hx hy)
  · by_cases hxy : x = y
    · have : ∀ s : IntNode C → Bool, ¬ CatBefore C s x y := fun s ⟨h, _⟩ => h hxy
      simp only [this]; exact measurable_const
    · have e : ∀ s : IntNode C → Bool, CatBefore C s x y ↔
          (OnMinSide C x y ↔ s ⟨clusterOf C x y, x, y, hxy, rfl⟩ = true) :=
        fun s => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxy, h⟩⟩
      simp only [e]
      refine measurable_const.iff ?_
      have hg : Measurable (fun p : ℕ × (ℕ × ℕ → Bool) => p.2 (j, p.1)) :=
        measurable_from_prod_countable_right (fun n => measurable_pi_apply (j, n))
      have := hg.comp (hx.snd.prodMk ((measurable_pi_apply
        (⟨clusterOf C x y, x, y, hxy, rfl⟩ : IntNode C)).comp measurable_snd))
      exact this.eq_const true

lemma meas_psi (a b c : X) :
    Measurable (fun us : (X → ℕ → ℝ × ℕ) × (IntNode C → ℕ × ℕ → Bool) =>
      psiRel C us.1 us.2 a b c) := by
  unfold psiRel Between
  refine measurable_const.and (measurable_const.and (measurable_const.and ?_))
  exact Measurable.forall fun j => Measurable.not
    ((((meas_ruleLt C j b a).and (meas_ruleLt C j a c))).or
      ((meas_ruleLt C j c a).and (meas_ruleLt C j a b)))

lemma eq_decide_iff (b : Bool) (p : Prop) [Decidable p] : (b = decide p) ↔ (b = true ↔ p) := by
  cases b <;> simp

lemma meas_E0 (R : X → X → X → Bool) :
    MeasurableSet {us : (X → ℕ → ℝ × ℕ) × (IntNode C → ℕ × ℕ → Bool) |
      ∀ a b c, R a b c = decide (psiRel C us.1 us.2 a b c)} := by
  apply measurableSet_setOfPred.mpr
  refine Measurable.forall fun a => Measurable.forall fun b => Measurable.forall fun c => ?_
  simp_rw [eq_decide_iff]
  exact measurable_const.iff (meas_psi C a b c)

end MeasSets
end PhyloCSP.RMAux




namespace PhyloCSP.RMAux
open PhyloCSP

def encLt (a b : Z) : Bool := decide (Encodable.encode a < Encodable.encode b)

lemma encLt_order : IsStrictTotalOrder Z (fun a b => encLt a b = true) where
  trichotomous a b hab hba := by
    simp only [encLt, decide_eq_true_eq, not_lt] at hab hba
    exact Encodable.encode_injective (le_antisymm hba hab)
  irrefl a := by simp [encLt]
  trans a b c := by
    simp only [encLt, decide_eq_true_eq]; exact lt_trans

instance fairCoin_prob : IsProbabilityMeasure fairCoin := by
  unfold fairCoin; infer_instance

instance coinMeasure_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

abbrev Ω0 : Type := (Z → Z → Z → Bool) × (ℕ × (Z × Z) → Bool)

open Classical in
noncomputable def ltF (ω : Ω0) : ℕ → Z → Z → Bool :=
  if IsTreeRel ω.1 then (fun j a b => decide (sampledOrder ω.1 ω.2 j a b))
  else (fun _ a b => encLt a b)

lemma exists_emb (S : Finset ℕ) (T : Pattern ↥S) :
    ∃ x : ↥S ↪ Z, ∀ a b c, T.1 a b c = fraisseRel (x a) (x b) (x c) := by
  obtain ⟨_, _, _, huniv, _⟩ := theorem_7_4.1
  obtain ⟨f, hf⟩ := huniv _ (T.relabel (Fintype.equivFin ↥S))
  refine ⟨(Fintype.equivFin ↥S).toEmbedding.trans f, fun a b c => ?_⟩
  simp [hf, Pattern.relabel, Pattern.comap]

theorem main (F : TreeTransformation) (hF : Consistent F) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (α : Ω → Measure (ℕ → ℝ × ℕ)) (ν : Ω → Measure (ℕ × ℕ → Bool)),
      Measurable α ∧ Measurable ν ∧
      (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
      ∀ (S : Finset ℕ) (T : Pattern ↥S) (R : Pattern ↥S),
        F.law S T R = ∫⁻ ω, ((Measure.pi fun _ : ↥S => α ω).prod
          (Measure.pi fun _ : IntNode T.1 => ν ω))
            {us | ∀ a b c, R.1 a b c = decide (psiRel T.1 us.1 us.2 a b c)} ∂P := by
  classical
  obtain ⟨μ, hμT, hμinv, hμlaw⟩ := invariant_extension F hF
  haveI : IsProbabilityMeasure μ := hμT.1
  obtain ⟨hmeasS, horderS, hinvS⟩ := sampledOrder_invariant μ hμT hμinv
  have h10 := (lemma_10_1 μ hμT).1
  have htree_ae : ∀ᵐ ω ∂(μ.prod coinMeasure), IsTreeRel ω.1 :=
    Measure.quasiMeasurePreserving_fst.ae hμT.2
  have hmeasT : MeasurableSet {ω : Ω0 | IsTreeRel ω.1} := meas_tree.preimage measurable_fst
  have hltm : Measurable ltF := by
    unfold ltF
    exact Measurable.ite hmeasT hmeasS measurable_const
  have horder : ∀ ω j, IsStrictTotalOrder Z (fun a b => ltF ω j a b = true) := by
    intro ω j
    by_cases h : IsTreeRel ω.1
    · simp only [ltF, if_pos h, decide_eq_true_eq]
      exact horderS ω.1 h ω.2 j
    · simp only [ltF, if_neg h]
      exact encLt_order
  have hae : ∀ᵐ ω ∂(μ.prod coinMeasure),
      ltF ω = fun j a b => decide (sampledOrder ω.1 ω.2 j a b) :=
    htree_ae.mono fun ω h => by simp only [ltF, if_pos h]
  have hinvL : ∀ g ∈ AutF, (μ.prod coinMeasure).map (fun ω j a b => ltF ω j (g a) (g b)) =
      (μ.prod coinMeasure).map ltF := by
    intro g hg
    rw [Measure.map_congr hae, ← hinvS g hg]
    apply Measure.map_congr
    filter_upwards [hae] with ω h
    simp only [h]
  obtain ⟨Ω', mΩ', P', hP', π, hπ, hπP, U, Rv, α, ν, hU, hR, hα, hν, hαp, hνp, hνs, hjoint,
    hrule⟩ := rep_invariant (μ.prod coinMeasure) ltF hltm horder hinvL
  refine ⟨Ω', mΩ', P', hP', α, ν, hα, hν, hαp, hνp, hνs, ?_⟩
  intro S T R
  obtain ⟨x, hx⟩ := exists_emb S T
  rw [← hμlaw S x T hx R]
  -- Step B
  set ED : Set (Z → Z → Z → Bool) := {D | ∀ a b c, D (x a) (x b) (x c) = R.1 a b c} with hED
  have stepB : μ ED = (μ.prod coinMeasure) (ED ×ˢ Set.univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  -- Step C
  set EL : Set Ω0 := {ω | ∀ a b c, R.1 a b c = decide (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
    ∀ j, ¬ Between (fun u v => ltF ω j u v = true) (x a) (x b) (x c))} with hEL
  have stepC : (μ.prod coinMeasure) (ED ×ˢ Set.univ) = (μ.prod coinMeasure) EL := by
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [htree_ae, h10] with ω htr h10ω
    have hfun : ∀ j, (fun u v => ltF ω j u v = true) = sampledOrder ω.1 ω.2 j := by
      intro j; funext u v; simp [ltF, if_pos htr]
    have key : ∀ a b c, ω.1 (x a) (x b) (x c) = decide (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
        ∀ j, ¬ Between (fun u v => ltF ω j u v = true) (x a) (x b) (x c)) := by
      intro a b c
      simp only [hfun]
      by_cases hd : x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c
      · obtain ⟨h1, h2, h3⟩ := hd
        have := h10ω (x a) (x b) (x c) h1 h2 h3
        cases hω : ω.1 (x a) (x b) (x c)
        · rw [hω] at this
          symm; simp only [decide_eq_false_iff_not]
          intro ⟨_, _, _, hb⟩; exact absurd (this.mpr hb) (by simp)
        · rw [hω] at this
          symm; simp only [decide_eq_true_eq]
          exact ⟨h1, h2, h3, this.mp rfl⟩
      · have h4 := htr.2.2.2 (x a) (x b) (x c) (by
          by_contra hc; push Not at hc; exact hd hc)
        rw [h4]; symm
        simp only [decide_eq_false_iff_not]
        intro ⟨h1, h2, h3, _⟩; exact hd ⟨h1, h2, h3⟩
    simp only [Set.mem_prod, Set.mem_univ, and_true, hED, hEL, Set.mem_ofPred_eq, key]
    constructor
    · intro h a b c; exact (h a b c).symm
    · intro h a b c; exact (h a b c).symm
  -- Step D
  have hcoord : ∀ j u v, Measurable (fun ω : Ω0 => ltF ω j u v = true) := fun j u v =>
    ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp
      ((measurable_pi_apply j).comp hltm))).eq_const true
  have hELm : MeasurableSet EL := by
    apply measurableSet_setOfPred.mpr
    refine Measurable.forall fun a => Measurable.forall fun b => Measurable.forall fun c => ?_
    simp_rw [eq_decide_iff]
    refine measurable_const.iff (measurable_const.and (measurable_const.and
      (measurable_const.and ?_)))
    unfold Between
    exact Measurable.forall fun j => Measurable.not
      (((hcoord j _ _).and (hcoord j _ _)).or ((hcoord j _ _).and (hcoord j _ _)))
  have stepD : (μ.prod coinMeasure) EL = P' (π ⁻¹' EL) := by
    rw [← hπP, Measure.map_apply hπ hELm]
  -- Step E
  set EU : Set Ω' := {ω | ∀ a b c, R.1 a b c = decide (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
    ∀ j, ¬ Between (fun u v => ruleZ (U ω) (Rv ω) j u v) (x a) (x b) (x c))} with hEU
  have stepE : P' (π ⁻¹' EL) = P' EU := by
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hrule] with ω hω
    simp only [Set.mem_preimage, hEL, hEU, Set.mem_ofPred_eq]
    have : ∀ a b c, (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
        ∀ j, ¬ Between (fun u v => ltF (π ω) j u v = true) (x a) (x b) (x c)) ↔
        (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
        ∀ j, ¬ Between (fun u v => ruleZ (U ω) (Rv ω) j u v) (x a) (x b) (x c)) := by
      intro a b c
      constructor
      · rintro ⟨h1, h2, h3, H⟩
        refine ⟨h1, h2, h3, fun j => ?_⟩
        have := H j
        unfold Between at *
        beta_reduce at *
        rwa [hω j _ _ (Ne.symm h1), hω j _ _ h2, hω j _ _ (Ne.symm h2), hω j _ _ h1] at this
      · rintro ⟨h1, h2, h3, H⟩
        refine ⟨h1, h2, h3, fun j => ?_⟩
        have := H j
        unfold Between at *
        beta_reduce at *
        rwa [hω j _ _ (Ne.symm h1), hω j _ _ h2, hω j _ _ (Ne.symm h2), hω j _ _ h1]
    simp only [decide_eq_decide.mpr (this _ _ _)]
  -- Step F
  set Ψ : Ω' → (↥S → ℕ → ℝ × ℕ) × (IntNode T.1 → ℕ × ℕ → Bool) :=
    fun ω => (fun a => U ω (x a), fun K => Rv ω (vtxOf T x K)) with hΨ
  set Φ : (↥S → ℕ → ℝ × ℕ) × (IntNode T.1 → ℕ × ℕ → Bool) →
      (↥S → ℕ → ℝ × ℕ) × (IntNode T.1 → ℕ × ℕ → Bool) :=
    fun us => (us.1, fun k i => xor (us.2 k i) (flipOf T x k)) with hΦ
  set E0 : Set ((↥S → ℕ → ℝ × ℕ) × (IntNode T.1 → ℕ × ℕ → Bool)) :=
    {us | ∀ a b c, R.1 a b c = decide (psiRel T.1 us.1 us.2 a b c)} with hE0
  have stepF : EU = Ψ ⁻¹' (Φ ⁻¹' E0) := by
    ext ω
    simp only [hEU, hΨ, hΦ, hE0, Set.mem_preimage, Set.mem_ofPred_eq]
    have : ∀ a b c, decide (psiRel T.1 (fun a => U ω (x a))
        (fun k i => xor (Rv ω (vtxOf T x k) i) (flipOf T x k)) a b c) =
        decide (x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c ∧
          ∀ j, ¬ Between (fun u v => ruleZ (U ω) (Rv ω) j u v) (x a) (x b) (x c)) :=
      fun a b c => decide_eq_decide.mpr (psiRel_iff T x hx (U ω) (Rv ω) a b c)
    simp only [this]
  -- Step G
  have hΨm : Measurable Ψ :=
    (measurable_pi_lambda _ (fun a => (measurable_pi_apply (x a)).comp hU)).prodMk
      (measurable_pi_lambda _ (fun K => (measurable_pi_apply (vtxOf T x K)).comp hR))
  have hΦm : Measurable Φ := by
    refine measurable_fst.prodMk (measurable_pi_lambda _ (fun k => measurable_pi_lambda _
      (fun i => ?_)))
    exact (measurable_of_countable (fun c : Bool => xor c (flipOf T x k))).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))
  have hE0m : MeasurableSet E0 := meas_E0 T.1 R.1
  haveI : ∀ ω, IsProbabilityMeasure (α ω) := hαp
  haveI : ∀ ω, IsProbabilityMeasure (ν ω) := hνp
  have hjS : ∀ (A : ↥S → Set (ℕ → ℝ × ℕ)) (B : IntNode T.1 → Set (ℕ × ℕ → Bool)),
      (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
      P' {ω | (∀ i, (Ψ ω).1 i ∈ A i) ∧ ∀ k, (Ψ ω).2 k ∈ B k} =
        ∫⁻ ω, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P' := by
    intro A B hA hB
    set eS := (Fintype.equivFin ↥S).symm
    set eK := (Fintype.equivFin (IntNode T.1)).symm
    have hv : ∀ k, ∃ a b : Z, a ≠ b ∧
        (eK.toEmbedding.trans ⟨vtxOf T x, vtxOf_inj T x hx⟩) k = leafJoin (zSet a) (zSet b) := by
      intro k
      obtain ⟨h0, hK0⟩ := (eK k).2.choose_spec.choose_spec
      exact ⟨_, _, fun e => h0 (x.injective e), vtxOf_eq T x hx _ h0 hK0⟩
    have := hjoint _ _ (eS.toEmbedding.trans x) (eK.toEmbedding.trans ⟨vtxOf T x, vtxOf_inj T x hx⟩)
      hv (fun i => A (eS i)) (fun k => B (eK k)) (fun i => hA _) (fun k => hB _)
      Set.univ MeasurableSet.univ
    rw [show {ω | (α ω, ν ω) ∈ (Set.univ : Set (Measure (ℕ → ℝ × ℕ) × Measure (ℕ × ℕ → Bool)))}
      = Set.univ from Set.eq_univ_of_forall (fun _ => trivial), Measure.restrict_univ] at this
    have hprod : ∀ ω, (∏ i, α ω (A (eS i))) * ∏ k, ν ω (B (eK k)) =
        (∏ i, α ω (A i)) * ∏ k, ν ω (B k) := by
      intro ω
      rw [Fintype.prod_equiv eS (fun i => α ω (A (eS i))) (fun i => α ω (A i)) (fun _ => rfl),
        Fintype.prod_equiv eK (fun k => ν ω (B (eK k))) (fun k => ν ω (B k)) (fun _ => rfl)]
    simp only [hprod] at this
    rw [← this]
    congr 1
    ext ω
    simp only [hΨ, Set.mem_ofPred_eq, Set.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun i => h1 _, fun k => h2 _⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by simpa using h1 (eS.symm i), fun k => by simpa using h2 (eK.symm k)⟩
  have hjm := joint_map P' α ν hα hν (fun ω => (Ψ ω).1) (fun ω => (Ψ ω).2) hΨm.fst hΨm.snd hjS
  have hk := kprod_meas (ι := ↥S) (κ := IntNode T.1) α ν hα hν
  have stepG : P' (Ψ ⁻¹' (Φ ⁻¹' E0)) = ∫⁻ ω, kprod (ι := ↥S) (κ := IntNode T.1) (α ω) (ν ω) E0 ∂P' := by
    rw [← Measure.map_apply hΨm (hΦm hE0m)]
    have e1 : P'.map Ψ = P'.map (fun ω => ((Ψ ω).1, (Ψ ω).2)) := rfl
    rw [e1, hjm, Measure.bind_apply (hΦm hE0m) hk.aemeasurable]
    apply lintegral_congr
    intro ω
    rw [← Measure.map_apply hΦm hE0m, hΦ, flip_kprod (α ω) (ν ω) (hνs ω) (flipOf T x)]
  rw [stepB, stepC, stepD, stepE, stepF, stepG]
  rfl

end PhyloCSP.RMAux


open PhyloCSP in
theorem solution (F : TreeTransformation) (hF : Consistent F) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (α : Ω → Measure (ℕ → ℝ × ℕ)) (ν : Ω → Measure (ℕ × ℕ → Bool)),
      Measurable α ∧ Measurable ν ∧
      (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
      ∀ (S : Finset ℕ) (T : Pattern ↥S) (R : Pattern ↥S),
        F.law S T R = ∫⁻ ω, ((Measure.pi fun _ : ↥S => α ω).prod
          (Measure.pi fun _ : IntNode T.1 => ν ω))
            {us | ∀ a b c, R.1 a b c = decide (psiRel T.1 us.1 us.2 a b c)} ∂P :=
  PhyloCSP.RMAux.main F hF
