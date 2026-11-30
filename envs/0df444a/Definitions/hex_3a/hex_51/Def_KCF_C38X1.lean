-- Prove2me | Definitions.hex_3a.hex_51.Def_KCF_C38X1
-- name    : KCF_C38X1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:48:06.116433+00:00
-- url     : https://prove2.me/theorems/3a511884-4754-46eb-b156-f16176d563fa
-- title:
--   Two-block list-coloring I: the entry-palette instance and the parsing phase
-- statement:
--   Given a list instance $(G,L)$ on $n$ vertices and a block $Q$ of colours, number the list entries $e=0,1,\dots,E-1$ vertex by vertex, with colour $\mathrm{val}(e)$ and owner vertex $\mathrm{own}(e)$. The two-block instance $f(J)$ has the same graph, palette $P=\{0,\dots,E-1\}$, block $Q'=\{e : \mathrm{val}(e)\in Q\}$, and domain
--
--   $$V_e=\begin{cases}\{u : \mathrm{val}(e)\in L(u)\} & \text{if } e \text{ is the first entry of its colour},\\ \emptyset & \text{otherwise.}\end{cases}$$
--
--   This file proves that $f(J)$ is a yes-instance exactly when $(G,L)$ is list colourable, that $|D_{Q'}|=n-|B|$ and $|D_{R'}|=n-|A|$ with $A=\{v: L(v)\subseteq Q\}$, $B=\{v : L(v)\cap Q=\emptyset\}$, computes the encoding of $f(J)$, and verifies the first phases of a RAM program that builds this encoding from the encoding of $J$ (parsing the lists into entry arrays, writing the header and the adjacency bits).
--
--   **Formalization Note** Part of a machine-checked library for the RAM model of Section 3.2; it reduces Corollary 3.8 to Theorem 3.7.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Corollary 3.8 (Two-block list-coloring), p. 11

import Mathlib
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Definitions.hex_6b.hex_32.Def_KCF_Enc
import Definitions.hex_30.hex_55.Def_KCF_Sim_G

section
open Classical

namespace KColoringFaster.ListBootstrap
open KColoringFaster.ListBootstrap.Enc

noncomputable def entB (I : ListInstance) (v : ℕ) : List (ℕ × ℕ) :=
  (List.range (szN I v)).map fun k => (colN I v k, v)

noncomputable def ents (I : ListInstance) : List (ℕ × ℕ) := (List.range I.n).flatMap (entB I)

noncomputable def NE (I : ListInstance) : ℕ := (ents I).length

noncomputable def val (I : ListInstance) (e : ℕ) : ℕ := ((ents I).getD e (0, 0)).1

noncomputable def own (I : ListInstance) (e : ℕ) : ℕ := ((ents I).getD e (0, 0)).2

def IsFirst (I : ListInstance) (e : ℕ) : Prop := ∀ j < e, val I j ≠ val I e

theorem LN_fin (I : ListInstance) (u : Fin I.n) : LN I u = I.L u := by simp [LN, u.isLt]

theorem LN_ge (I : ListInstance) (u : ℕ) (h : I.n ≤ u) : LN I u = ∅ := by
  simp [LN]; omega

theorem mem_LN_iff (I : ListInstance) (v c : ℕ) : c ∈ LN I v ↔ ∃ k < szN I v, colN I v k = c := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
  simp only [szN, colN]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, by simpa [Finset.length_sort] using hk, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < ((LN I v).sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hk
    exact ⟨k, hk', by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']⟩

theorem mem_ents (I : ListInstance) (c u : ℕ) : (c, u) ∈ ents I ↔ c ∈ LN I u := by
  simp only [ents, entB, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v, _, k, hk, rfl, rfl⟩
    exact (mem_LN_iff I v _).2 ⟨k, hk, rfl⟩
  · intro h
    have hu : u < I.n := by
      by_contra hu; rw [LN_ge I u (by omega)] at h; simp at h
    obtain ⟨k, hk, rfl⟩ := (mem_LN_iff I u c).1 h
    exact ⟨u, hu, k, hk, rfl, rfl⟩

theorem ents_mem (I : ListInstance) (e : ℕ) (he : e < NE I) : (val I e, own I e) ∈ ents I := by
  unfold val own NE at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  simp

theorem val_mem (I : ListInstance) (e : ℕ) (he : e < NE I) : val I e ∈ LN I (own I e) :=
  (mem_ents I _ _).1 (ents_mem I e he)

theorem own_lt (I : ListInstance) (e : ℕ) (he : e < NE I) : own I e < I.n := by
  have := val_mem I e he
  by_contra h; rw [LN_ge I _ (by omega)] at this; simp at this

theorem exists_idx (I : ListInstance) (c u : ℕ) (h : c ∈ LN I u) :
    ∃ e < NE I, val I e = c ∧ own I e = u := by
  obtain ⟨e, he, hg⟩ := List.mem_iff_getElem.1 ((mem_ents I c u).2 h)
  refine ⟨e, he, ?_, ?_⟩ <;>
    simp [val, own, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, hg]

theorem exists_first (I : ListInstance) (c : ℕ) (h : ∃ e < NE I, val I e = c) :
    ∃ e < NE I, IsFirst I e ∧ val I e = c := by
  refine ⟨Nat.find h, (Nat.find_spec h).1, fun j hj hv => ?_, (Nat.find_spec h).2⟩
  exact Nat.find_min h hj ⟨by have := (Nat.find_spec h).1; omega, by rw [hv]; exact (Nat.find_spec h).2⟩

theorem first_unique (I : ListInstance) (e e' : ℕ) (h : IsFirst I e) (h' : IsFirst I e')
    (hv : val I e = val I e') : e = e' := by
  rcases lt_trichotomy e e' with hl | hl | hl
  · exact absurd hv (h' e hl)
  · exact hl
  · exact absurd hv.symm (h e' hl)

noncomputable def fQ (J : ListQInstance) : TwoBlockInstance where
  n := J.I.n
  G := J.I.G
  P := Finset.range (NE J.I)
  Q := (Finset.range (NE J.I)).filter fun e => val J.I e ∈ J.Q
  hQP := Finset.filter_subset _ _
  V := fun e => if IsFirst J.I e then Finset.univ.filter fun u => val J.I e ∈ J.I.L u else ∅

theorem LN_lt (I : ListInstance) (u : ℕ) (h : u < I.n) : LN I u = I.L ⟨u, h⟩ := by simp [LN, h]

theorem mem_V (J : ListQInstance) (e : ℕ) (u : Fin (fQ J).n) :
    u ∈ (fQ J).V e ↔ IsFirst J.I e ∧ val J.I e ∈ LN J.I u.val := by
  obtain ⟨u, hu⟩ := u
  have hu' : u < J.I.n := hu
  rw [LN_lt J.I u hu']
  show (⟨u, hu'⟩ : Fin J.I.n) ∈ (if IsFirst J.I e then
    (Finset.univ.filter fun w : Fin J.I.n => val J.I e ∈ J.I.L w) else ∅) ↔ _
  split_ifs with h
  · simp [Finset.mem_filter, h]
  · simp [h]

theorem fQ_yes (J : ListQInstance) : (fQ J).Yes ↔ ListColorable J.I := by
  constructor
  · rintro ⟨φ, hφ, hpr⟩
    refine ⟨fun v => val J.I (φ v), fun v => ?_, fun u v huv he => ?_⟩
    · have := ((mem_V J _ v).1 (hφ v).2).2; rwa [LN_fin] at this
    · have h1 := ((mem_V J _ u).1 (hφ u).2).1
      have h2 := ((mem_V J _ v).1 (hφ v).2).1
      exact hpr u v huv (first_unique J.I _ _ h1 h2 he)
  · rintro ⟨c, hc, hpr⟩
    have hex : ∀ v : Fin J.I.n, ∃ e < NE J.I, IsFirst J.I e ∧ val J.I e = c v := fun v => by
      obtain ⟨e, he, hv, _⟩ := exists_idx J.I (c v) v (by rw [LN_fin]; exact hc v)
      exact exists_first J.I _ ⟨e, he, hv⟩
    choose φ hφ using hex
    refine ⟨φ, fun v => ⟨?_, ?_⟩, fun u v huv he => ?_⟩
    · simp [fQ, (hφ v).1]
    · have key : ∀ w : Fin J.I.n, val J.I (φ w) ∈ LN J.I w.val := fun w => by
        rw [LN_fin, (hφ w).2.2]; exact hc w
      exact (mem_V J (φ v) v).2 ⟨(hφ v).2.1, key v⟩
    · apply hpr u v huv
      rw [← (hφ u).2.2, ← (hφ v).2.2]; show val J.I (φ u) = val J.I (φ v); rw [he]

theorem mem_DQ (J : ListQInstance) (u : Fin (fQ J).n) :
    u ∈ (fQ J).DQ ↔ ¬ Disjoint (LN J.I u.val) J.Q := by
  rw [Finset.not_disjoint_iff]
  unfold TwoBlockInstance.DQ
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hu⟩
    have hfe : e < NE J.I ∧ val J.I e ∈ J.Q := by simpa [fQ] using he
    exact ⟨_, ((mem_V J e u).1 hu).2, hfe.2⟩
  · rintro ⟨c, hcL, hcQ⟩
    obtain ⟨e0, he0, hv0, _⟩ := exists_idx J.I c u hcL
    obtain ⟨e, he, hf, hv⟩ := exists_first J.I c ⟨e0, he0, hv0⟩
    refine ⟨e, by simp [fQ, he, hv, hcQ], (mem_V J e u).2 ⟨hf, by rw [hv]; exact hcL⟩⟩

theorem mem_DR (J : ListQInstance) (u : Fin (fQ J).n) :
    u ∈ (fQ J).DR ↔ ¬ (LN J.I u.val ⊆ J.Q) := by
  rw [Finset.not_subset]
  unfold TwoBlockInstance.DR
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hu⟩
    have hfe : e < NE J.I ∧ val J.I e ∉ J.Q := by
      simp only [fQ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at he; tauto
    exact ⟨_, ((mem_V J e u).1 hu).2, hfe.2⟩
  · rintro ⟨c, hcL, hcQ⟩
    obtain ⟨e0, he0, hv0, _⟩ := exists_idx J.I c u hcL
    obtain ⟨e, he, hf, hv⟩ := exists_first J.I c ⟨e0, he0, hv0⟩
    refine ⟨e, by simp [fQ, he, hv, hcQ], (mem_V J e u).2 ⟨hf, by rw [hv]; exact hcL⟩⟩

theorem card_DQ (J : ListQInstance) : (fQ J).DQ.card = J.I.n - J.supportedR.card := by
  have h : ∀ u : Fin J.I.n, u ∈ (fQ J).DQ ↔ u ∉ J.supportedR := fun u => by
    refine (mem_DQ J u).trans ?_
    simp [ListQInstance.supportedR, LN_fin]
  have e : (fQ J).DQ = (J.supportedR)ᶜ := Finset.ext fun u => (h u).trans Finset.mem_compl.symm
  calc (fQ J).DQ.card = (J.supportedR)ᶜ.card := congrArg Finset.card e
    _ = J.I.n - J.supportedR.card := by rw [Finset.card_compl, Fintype.card_fin]

theorem card_DR (J : ListQInstance) : (fQ J).DR.card = J.I.n - J.supportedQ.card := by
  have h : ∀ u : Fin J.I.n, u ∈ (fQ J).DR ↔ u ∉ J.supportedQ := fun u => by
    refine (mem_DR J u).trans ?_
    simp [ListQInstance.supportedQ, LN_fin]
  have e : (fQ J).DR = (J.supportedQ)ᶜ := Finset.ext fun u => (h u).trans Finset.mem_compl.symm
  calc (fQ J).DR.card = (J.supportedQ)ᶜ.card := congrArg Finset.card e
    _ = J.I.n - J.supportedQ.card := by rw [Finset.card_compl, Fintype.card_fin]

noncomputable def memL (J : ListQInstance) (e : ℕ) : List ℕ :=
  (List.range J.I.n).filter fun u => decide (IsFirst J.I e ∧ val J.I e ∈ LN J.I u)

noncomputable def blkY (J : ListQInstance) (e : ℕ) : List ℤ :=
  [(e : ℤ), if val J.I e ∈ J.Q then 1 else 0] ++
    (((memL J e).length : ℤ) :: (memL J e).map fun u : ℕ => (u : ℤ))

theorem sort_fin_eq (n : ℕ) (s : Finset (Fin n)) :
    (s.sort (· ≤ ·)).map (fun v : Fin n => (v : ℕ)) =
      (List.range n).filter (fun u => decide (∃ h : u < n, (⟨u, h⟩ : Fin n) ∈ s)) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ h1 h2; omega
  · exact List.Pairwise.map _ (fun a b h => h) (Finset.pairwise_sort _ _)
  · exact List.Pairwise.filter _ (List.pairwise_le_range)
  · rw [List.perm_ext_iff_of_nodup]
    · intro a
      simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.isLt, v.isLt, hv⟩
      · rintro ⟨_, h, hs⟩; exact ⟨_, hs, rfl⟩
    · exact (Finset.sort_nodup _ _).map Fin.val_injective
    · exact List.nodup_range.filter _

theorem encV_eq (J : ListQInstance) (e : ℕ) :
    encVertexSet ((fQ J).V e) = ((memL J e).length : ℤ) :: (memL J e).map fun u : ℕ => (u : ℤ) := by
  have key : (((fQ J).V e).sort (· ≤ ·)).map (fun v : Fin (fQ J).n => (v : ℕ)) = memL J e := by
    rw [sort_fin_eq]; unfold memL
    show List.filter _ (List.range J.I.n) = _
    congr 1; funext u
    by_cases hu : u < J.I.n
    · have hu' : u < (fQ J).n := hu
      simp only [hu', exists_true_left]
      exact Bool.decide_congr (mem_V J e ⟨u, hu⟩)
    · have hu' : ¬ u < (fQ J).n := hu
      simp only [hu', IsEmpty.exists_iff, decide_false]
      rw [LN_ge J.I u (by omega)]; simp
  unfold encVertexSet
  have hc : ((fQ J).V e).card = (memL J e).length := by
    rw [← key, List.length_map, Finset.length_sort]
  rw [hc, ← key]
  simp [← List.map_eq_flatMap]
theorem enc_fQ (J : ListQInstance) :
    encTwoBlock (fQ J) = ((J.I.n : ℤ) :: adjBits J.I.G) ++
      ((NE J.I : ℤ) :: (List.range (NE J.I)).flatMap (blkY J)) := by
  unfold encTwoBlock
  have hP : (fQ J).P = Finset.range (NE J.I) := rfl
  rw [hP, Finset.sort_range, Finset.card_range]
  congr 2
  simp only [List.flatMap]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  rw [encV_eq]
  simp [blkY, fQ, he]

end KColoringFaster.ListBootstrap
end

section
open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

noncomputable def qs (J : ListQInstance) (j : ℕ) : ℕ := (J.Q.sort (· ≤ ·)).getD j 0

theorem mem_Q_iff (J : ListQInstance) (c : ℕ) : c ∈ J.Q ↔ ∃ j < J.Q.card, qs J j = c := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
  simp only [qs]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, by simpa [Finset.length_sort] using hk, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < (J.Q.sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hk
    exact ⟨k, hk', by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']⟩

noncomputable def xL (J : ListQInstance) : ℕ := (encListQ J).length

theorem xL_eq (J : ListQInstance) : xL J = offN J.I J.I.n + 1 + J.Q.card := by
  simp [xL, encListQ, encList_length, length_encFinset]; ring

theorem xq_list (J : ListQInstance) (j : ℕ) (hj : j < offN J.I J.I.n) :
    (encListQ J).getD j 0 = (encList J.I).getD j 0 := by
  unfold encListQ; rw [List.getD_append _ _ _ _ (by rw [encList_length]; exact hj)]

theorem xq_qcard (J : ListQInstance) : (encListQ J).getD (offN J.I J.I.n) 0 = J.Q.card := by
  unfold encListQ
  rw [List.getD_append_right _ _ _ _ (by rw [encList_length]), encList_length, Nat.sub_self]
  simp [encFinset]

theorem xq_q (J : ListQInstance) (j : ℕ) (hj : j < J.Q.card) :
    (encListQ J).getD (offN J.I J.I.n + 1 + j) 0 = qs J j := by
  unfold encListQ
  rw [List.getD_append_right _ _ _ _ (by rw [encList_length]; omega), encList_length,
    show offN J.I J.I.n + 1 + j - offN J.I J.I.n = j + 1 by omega]
  simp only [encFinset, List.getD_cons_succ, qs]
  have hk' : j < (J.Q.sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', ← List.map_eq_flatMap]

theorem offN_zero (I : ListInstance) : offN I 0 = 1 + I.n * I.n := by simp [offN]

theorem offN_mono (I : ListInstance) (v w : ℕ) (h : v ≤ w) : offN I v ≤ offN I w := by
  unfold offN
  have := Finset.sum_le_sum_of_subset (f := fun u => 1 + szN I u) (Finset.range_subset_range.mpr h)
  omega

noncomputable def eN (I : ListInstance) (v : ℕ) : ℕ := ∑ u ∈ Finset.range v, szN I u

theorem eN_succ (I : ListInstance) (v : ℕ) : eN I (v + 1) = eN I v + szN I v := by
  simp [eN, Finset.sum_range_succ]

theorem length_entB (I : ListInstance) (v : ℕ) : (entB I v).length = szN I v := by simp [entB]

theorem NE_eq (I : ListInstance) : NE I = eN I I.n := by
  simp only [NE, ents, length_flatMap_range, length_entB, eN]

theorem offN_eq (I : ListInstance) (v : ℕ) : offN I v = 1 + I.n * I.n + v + eN I v := by
  simp only [offN, eN, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem ents_at (I : ListInstance) (v k : ℕ) (hv : v < I.n) (hk : k < szN I v) :
    val I (eN I v + k) = colN I v k ∧ own I (eN I v + k) = v := by
  have h := getD_flatMap_range (entB I) (0, 0) I.n v k hv (by rw [length_entB]; exact hk)
  simp only [length_entB] at h
  have e : (entB I v).getD k (0, 0) = (colN I v k, v) := by
    simp [entB, List.getD_eq_getElem?_getD, hk]
  rw [e] at h
  unfold val own
  rw [show ents I = (List.range I.n).flatMap (entB I) from rfl]
  rw [show eN I v = ∑ u ∈ Finset.range v, szN I u from rfl, h]; simp

def PK : St := .seq (.wr (.add (.v 30) (.v 34)) (.rd (.v 33)))
  (.seq (.wr (.add (.v 31) (.v 34)) (.v 21))
  (.seq (.asg 33 (.add (.v 33) (.c 1))) (.asg 34 (.add (.v 34) (.c 1)))))

def PV : St := .seq (.seq (.asg 35 (.rd (.v 33))) (.asg 33 (.add (.v 33) (.c 1)))) (St.forL 22 (.v 35) PK)

def INIT : St := .seq (.asg 30 (.add (.v 18) (.c 16))) (.seq (.asg 31 (.add (.v 30) (.v 16)))
  (.seq (.asg 20 (.add (.add (.v 31) (.v 16)) (.c 16))) (.seq (.asg 32 (.rd (.v 17)))
  (.seq (.asg 33 (.add (.add (.v 17) (.c 1)) (.mul (.v 32) (.v 32)))) (.asg 34 (.c 0))))))

def PARSE : St := St.forL 21 (.v 32) PV

section
variable (J : ListQInstance)

noncomputable def iB : ℕ := inBase (xL J)
noncomputable def Ab : ℕ := iB J + xL J + 16
noncomputable def Ob : ℕ := Ab J + xL J
noncomputable def base : ℕ := Ob J + xL J + 16

theorem iB_eq : iB J = 16 * xL J + 64 := rfl

structure CB (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = xL J
  h17 : σ 17 = iB J
  h20 : σ 20 = base J
  h30 : σ 30 = Ab J
  h31 : σ 31 = Ob J
  h32 : σ 32 = J.I.n
  hin : ∀ j, j < xL J → σ (iB J + j) = (encListQ J).getD j 0

theorem CB.upd {σ : ℕ → ℤ} (h : CB J σ) (a : ℕ) (z : ℤ)
    (ha : (21 ≤ a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32) ∨ Ab J ≤ a) :
    CB J (Function.update σ a z) := by
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.h16
  · rw [Function.update_of_ne (by omega)]; exact h.h17
  · rw [Function.update_of_ne (by omega)]; exact h.h20
  · rw [Function.update_of_ne (by omega)]; exact h.h30
  · rw [Function.update_of_ne (by omega)]; exact h.h31
  · rw [Function.update_of_ne (by omega)]; exact h.h32
  · rw [Function.update_of_ne (by omega)]; exact h.hin j hj

def Arr (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∀ e, e < m → σ (Ab J + e) = val J.I e ∧ σ (Ob J + e) = own J.I e

def Zb (σ : ℕ → ℤ) : Prop := ∀ a, base J ≤ a → σ a = 0

theorem Arr.upd {m : ℕ} {σ : ℕ → ℤ} (h : Arr J m σ) (hm : m ≤ xL J) (a : ℕ) (z : ℤ)
    (ha : a < Ab J ∨ base J ≤ a) : Arr J m (Function.update σ a z) := by
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  intro e he
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h e he

theorem Zb.upd {σ : ℕ → ℤ} (h : Zb J σ) (a : ℕ) (z : ℤ) (ha : a < base J) :
    Zb J (Function.update σ a z) := by
  intro b hb; rw [Function.update_of_ne (by omega)]; exact h b hb

def PI (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  CB J σ ∧ σ 33 = iB J + offN J.I v ∧ σ 34 = eN J.I v ∧ Arr J (eN J.I v) σ ∧ Zb J σ

def PI2 (v k : ℕ) (σ : ℕ → ℤ) : Prop :=
  CB J σ ∧ σ 21 = v ∧ σ 35 = szN J.I v ∧ σ 33 = iB J + offN J.I v + 1 + k ∧
    σ 34 = eN J.I v + k ∧ Arr J (eN J.I v + k) σ ∧ Zb J σ

def BW (W : ℕ) : Prop := base J + 4 * (xL J + 4) * (xL J + 4) + 100 < 2 ^ W

theorem offN_lt_xL (v : ℕ) (hv : v ≤ J.I.n) : offN J.I v < xL J := by
  have := offN_mono J.I v J.I.n hv; rw [xL_eq]; omega

theorem eN_le_xL (v : ℕ) (hv : v ≤ J.I.n) : eN J.I v + J.I.n * J.I.n + v < xL J := by
  have := offN_lt_xL J v hv; rw [offN_eq] at this; omega

theorem Arr.upd2 {m : ℕ} {σ : ℕ → ℤ} (h : Arr J m σ) (a : ℕ) (z : ℤ)
    (ha : ∀ e, e < m → a ≠ Ab J + e ∧ a ≠ Ob J + e) : Arr J m (Function.update σ a z) := by
  intro e he
  rw [Function.update_of_ne (ha e he).1.symm, Function.update_of_ne (ha e he).2.symm]; exact h e he

theorem Arr.succ {m : ℕ} {σ : ℕ → ℤ} (h : Arr J m σ) (h1 : σ (Ab J + m) = val J.I m)
    (h2 : σ (Ob J + m) = own J.I m) : Arr J (m + 1) σ := by
  intro e he
  rcases Nat.lt_or_ge e m with h' | h'
  · exact h e h'
  · obtain rfl : e = m := by omega
    exact ⟨h1, h2⟩

theorem pk_ht (W : ℕ) (hW : BW J W) (v k : ℕ) (hv : v < J.I.n) (hk : k < szN J.I v) :
    SHT W PK (fun σ => PI2 J v k σ ∧ σ 22 = k) (fun σ => PI2 J v (k + 1) σ ∧ σ 22 = k) 19 := by
  unfold BW at hW
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hoff := offN_lt_xL J (v + 1) hv
  rw [offN_succ] at hoff
  have hoffm := offN_mono J.I (v + 1) J.I.n hv
  rw [offN_succ] at hoffm
  have heN := eN_le_xL J (v + 1) hv
  rw [eN_succ] at heN
  obtain ⟨hval, hown⟩ := ents_at J.I v k hv hk
  have hcol := encList_col J.I v k hv hk
  have hW0 : 16 ≤ 2 ^ W := by
    have : 16 ≤ base J := by rw [hb, hO, hA, hiB]; omega
    omega
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW0
  have hm : eN J.I v + k < xL J := by omega

  have s1 : SHT W (.wr (.add (.v 30) (.v 34)) (.rd (.v 33))) (fun σ => PI2 J v k σ ∧ σ 22 = k)
      (fun σ => (PI2 J v k σ ∧ σ 22 = k) ∧ σ (Ab J + (eN J.I v + k)) = colN J.I v k) 6 := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨⟨hC, h21, h35, h33, h34, hAr, hZ⟩, h22⟩
    have ev : σ ((σ 33).toNat) = (colN J.I v k : ℤ) := by
      rw [show (σ 33).toNat = iB J + (offN J.I v + 1 + k) by omega, hC.hin _ (by omega),
        xq_list J _ (by omega), hcol]
    have ea : (σ 30 + σ 34).toNat = Ab J + (eN J.I v + k) := by rw [hC.h30, h34]; omega
    simp only [Ex.ok, Ex.eval]
    refine ⟨⟨by norm_num, by norm_num, by rw [hC.h30, h34]; omega⟩, ⟨by norm_num, by omega⟩,
      by rw [hC.h30, h34]; omega, ?_⟩
    rw [ea, ev]
    refine ⟨⟨⟨hC.upd J _ _ (Or.inr (by omega)), ?_, ?_, ?_, ?_,
      hAr.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩), hZ.upd J _ _ (by omega)⟩, ?_⟩,
      by rw [Function.update_self]⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)

  have s2 : SHT W (.wr (.add (.v 31) (.v 34)) (.v 21))
      (fun σ => (PI2 J v k σ ∧ σ 22 = k) ∧ σ (Ab J + (eN J.I v + k)) = colN J.I v k)
      (fun σ => ((PI2 J v k σ ∧ σ 22 = k) ∧ σ (Ab J + (eN J.I v + k)) = colN J.I v k) ∧
        σ (Ob J + (eN J.I v + k)) = v) 5 := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨⟨⟨hC, h21, h35, h33, h34, hAr, hZ⟩, h22⟩, hA1⟩
    have ea : (σ 31 + σ 34).toNat = Ob J + (eN J.I v + k) := by rw [hC.h31, h34]; omega
    simp only [Ex.ok, Ex.eval]
    refine ⟨⟨by norm_num, by norm_num, by rw [hC.h31, h34]; omega⟩, by norm_num,
      by rw [hC.h31, h34]; omega, ?_⟩
    rw [ea, h21]
    refine ⟨⟨⟨⟨hC.upd J _ _ (Or.inr (by omega)), ?_, ?_, ?_, ?_,
      hAr.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩), hZ.upd J _ _ (by omega)⟩, ?_⟩, ?_⟩,
      by rw [Function.update_self]⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)

  have s3 : SHT W (.seq (.asg 33 (.add (.v 33) (.c 1))) (.asg 34 (.add (.v 34) (.c 1))))
      (fun σ => ((PI2 J v k σ ∧ σ 22 = k) ∧ σ (Ab J + (eN J.I v + k)) = colN J.I v k) ∧
        σ (Ob J + (eN J.I v + k)) = v)
      (fun σ => PI2 J v (k + 1) σ ∧ σ 22 = k) 8 := by
    apply SHT.of_wp (by decide) _ (by decide)
    rintro σ ⟨⟨⟨⟨hC, h21, h35, h33, h34, hAr, hZ⟩, h22⟩, hA1⟩, hO1⟩
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, ⟨by norm_num, by simpa using hWn, by rw [h33]; omega⟩, by norm_num, ?_⟩
    rw [Function.update_of_ne (by norm_num)]
    refine ⟨⟨by norm_num, by simpa using hWn, by rw [h34]; omega⟩, ?_⟩
    have hAr' : Arr J (eN J.I v + (k + 1)) σ := by
      rw [← Nat.add_assoc]; exact hAr.succ J (by rw [hA1, hval]) (by rw [hO1, hown])
    refine ⟨⟨(hC.upd J _ _ (Or.inl (by omega))).upd J _ _ (Or.inl (by omega)), ?_, ?_, ?_, ?_,
      (hAr'.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩)).upd2 J _ _ (fun e he => ⟨by omega, by omega⟩),
      (hZ.upd J _ _ (by omega)).upd J _ _ (by omega)⟩, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h21
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h35
    · rw [Function.update_of_ne (by omega), Function.update_self, h33]; push_cast; ring
    · rw [Function.update_self, h34]; push_cast; ring
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h22
  exact (SHT.seq s1 (SHT.seq s2 s3)).mono (fun _ h => h) (fun _ h => h) (by norm_num)

theorem PI2.upd {v k : ℕ} {σ : ℕ → ℤ} (h : PI2 J v k σ) (a : ℕ) (z : ℤ)
    (ha : 21 < a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 33 ∧ a ≠ 34 ∧ a ≠ 35) :
    PI2 J v k (Function.update σ a z) := by
  obtain ⟨hC, h21, h35, h33, h34, hAr, hZ⟩ := h
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  refine ⟨hC.upd J _ _ (Or.inl (by omega)), ?_, ?_, ?_, ?_,
    hAr.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩), hZ.upd J _ _ (by omega)⟩
  all_goals (rw [Function.update_of_ne (by omega)]; assumption)

theorem PI.upd {v : ℕ} {σ : ℕ → ℤ} (h : PI J v σ) (a : ℕ) (z : ℤ)
    (ha : 21 ≤ a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 33 ∧ a ≠ 34) :
    PI J v (Function.update σ a z) := by
  obtain ⟨hC, h33, h34, hAr, hZ⟩ := h
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  refine ⟨hC.upd J _ _ (Or.inl (by omega)), ?_, ?_,
    hAr.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩), hZ.upd J _ _ (by omega)⟩
  all_goals (rw [Function.update_of_ne (by omega)]; assumption)

def PKc : ℕ := 19

def PVc (s : ℕ) : ℕ := 4 + 5 + forCost s 1 PKc

theorem pv_ht (W : ℕ) (hW : BW J W) (v : ℕ) (hv : v < J.I.n) :
    SHT W PV (fun σ => PI J v σ ∧ σ 21 = v) (fun σ => PI J (v + 1) σ ∧ σ 21 = v)
      (PVc (szN J.I v)) := by
  have hW' := hW
  unfold BW at hW
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hoff := offN_lt_xL J (v + 1) hv
  rw [offN_succ] at hoff
  have hoffm := offN_mono J.I (v + 1) J.I.n hv
  rw [offN_succ] at hoffm
  have hsz := encList_size J.I v hv
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW
  have s1 : SHT W (.seq (.asg 35 (.rd (.v 33))) (.asg 33 (.add (.v 33) (.c 1))))
      (fun σ => PI J v σ ∧ σ 21 = v) (PI2 J v 0) 9 := by
    apply SHT.of_wp (by decide) _ (by decide)
    rintro σ ⟨⟨hC, h33, h34, hAr, hZ⟩, h21⟩
    have ev : σ ((σ 33).toNat) = (szN J.I v : ℤ) := by
      rw [show (σ 33).toNat = iB J + offN J.I v by omega, hC.hin _ (by omega),
        xq_list J _ (by omega), hsz]
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, by norm_num, ?_⟩
    rw [Function.update_of_ne (by norm_num), ev]
    refine ⟨⟨by norm_num, by simpa using hWn, by rw [h33]; omega⟩, ?_⟩
    refine ⟨(hC.upd J _ _ (Or.inl (by omega))).upd J _ _ (Or.inl (by omega)), ?_, ?_, ?_, ?_,
      (hAr.upd2 J _ _ (fun e he => ⟨by omega, by omega⟩)).upd2 J _ _ (fun e he => ⟨by omega, by omega⟩),
      (hZ.upd J _ _ (by omega)).upd J _ _ (by omega)⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h21
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self, h33]; push_cast; ring
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h34]; simp
  have s2 := SHT.forL (W := W) (i := 22) (hi := .v 35) (body := PK) (P := PI2 J v 0) (szN J.I v)
    (PI2 J v) (by norm_num) (by simp [Ex.depth]) (by have := eN_le_xL J (v+1) hv; rw [eN_succ] at this; omega)
    (fun σ h => h.upd J _ _ (by omega))
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.2.2.1⟩)
    (fun j σ z h => h.upd J _ _ (by omega))
    (fun k hk => pk_ht J W hW' v k hv hk)
  refine (SHT.seq s1 s2).mono (fun _ h => h) ?_ (by simp [PVc, PKc, Ex.size])
  rintro σ ⟨⟨hC, h21, h35, h33, h34, hAr, hZ⟩, _⟩
  refine ⟨⟨hC, ?_, ?_, ?_, hZ⟩, h21⟩
  · rw [h33, offN_succ]; push_cast; ring
  · rw [h34, eN_succ]; push_cast; ring
  · rw [eN_succ]; exact hAr

theorem xq_zero (J : ListQInstance) : (encListQ J).getD 0 0 = J.I.n := by
  rw [xq_list J 0 (by have := offN_mono J.I 0 J.I.n (Nat.zero_le _); rw [offN_zero] at this; omega),
    encList_getD_zero]

def P0 (σ : ℕ → ℤ) : Prop :=
  σ 16 = xL J ∧ σ 17 = iB J ∧ σ 18 = iB J + xL J ∧
    (∀ j, j < xL J → σ (iB J + j) = (encListQ J).getD j 0) ∧ ∀ a, iB J + xL J ≤ a → σ a = 0

theorem P0.upd {σ : ℕ → ℤ} (h : P0 J σ) (r : ℕ) (z : ℤ) (hr : 20 ≤ r ∧ r < 64) :
    P0 J (Function.update σ r z) := by
  obtain ⟨h16, h17, h18, hin, hz⟩ := h
  have hiB := iB_eq J
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩
  all_goals (rw [Function.update_of_ne (by omega)]; try (first | exact hin j hj | exact hz a ha | assumption))

theorem init_ht (W : ℕ) (hW : BW J W) :
    SHT W INIT (PreS (encListQ J)) (PI J 0) 30 := by
  unfold BW at hW
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hn := eN_le_xL J 0 (Nat.zero_le _)
  have hnn : J.I.n * J.I.n ≤ 4 * (xL J + 4) * (xL J + 4) := by nlinarith
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW
  have hW1 : (1 : ℤ).natAbs < 2 ^ W := by simpa using hWn
  have a1 : SHT W (.asg 30 (.add (.v 18) (.c 16))) (P0 J) (fun σ => P0 J σ ∧ σ 30 = Ab J) 4 := by
    apply SHT.asg (by decide)
    rintro σ h
    simp only [Ex.ok, Ex.eval, h.2.2.1]
    refine ⟨by norm_num, ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, h.upd J _ _ (by omega), ?_⟩
    rw [Function.update_self, hA]; push_cast; ring
  have a2 : SHT W (.asg 31 (.add (.v 30) (.v 16))) (fun σ => P0 J σ ∧ σ 30 = Ab J)
      (fun σ => (P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J) 4 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, h30⟩
    simp only [Ex.ok, Ex.eval, h30, h.1]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num, by omega⟩, ⟨h.upd J _ _ (by omega), ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h30
    · rw [Function.update_self, hO]; push_cast; ring
  have a3 : SHT W (.asg 20 (.add (.add (.v 31) (.v 16)) (.c 16)))
      (fun σ => (P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J)
      (fun σ => ((P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J) ∧ σ 20 = base J) 6 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨h, h30⟩, h31⟩
    simp only [Ex.ok, Ex.eval, h31, h.1]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩,
      ⟨⟨h.upd J _ _ (by omega), ?_⟩, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h30
    · rw [Function.update_of_ne (by norm_num)]; exact h31
    · rw [Function.update_self, hb]; push_cast; ring
  have a4 : SHT W (.asg 32 (.rd (.v 17)))
      (fun σ => ((P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J) ∧ σ 20 = base J)
      (fun σ => (((P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J) ∧ σ 20 = base J) ∧ σ 32 = J.I.n) 3 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨⟨h, h30⟩, h31⟩, h20⟩
    have e17 : σ ((iB J : ℕ) : ℤ).toNat = J.I.n := by
      rw [show ((iB J : ℕ) : ℤ).toNat = iB J + 0 by simp, h.2.2.2.1 0 (by omega), xq_zero]
    simp only [Ex.ok, Ex.eval, h.2.1, e17]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨⟨⟨h.upd J _ _ (by omega), ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h30
    · rw [Function.update_of_ne (by norm_num)]; exact h31
    · rw [Function.update_of_ne (by norm_num)]; exact h20
    · rw [Function.update_self]
  have a5 : SHT W (.seq (.asg 33 (.add (.add (.v 17) (.c 1)) (.mul (.v 32) (.v 32)))) (.asg 34 (.c 0)))
      (fun σ => (((P0 J σ ∧ σ 30 = Ab J) ∧ σ 31 = Ob J) ∧ σ 20 = base J) ∧ σ 32 = J.I.n)
      (PI J 0) 13 := by
    apply SHT.of_wp (by decide) _ (by decide)
    rintro σ ⟨⟨⟨⟨h, h30⟩, h31⟩, h20⟩, h32⟩
    have hm : (J.I.n : ℤ) * J.I.n = ((J.I.n * J.I.n : ℕ) : ℤ) := by push_cast; ring
    simp only [wp, Ex.ok, Ex.eval, h.2.1, h32, hm]
    refine ⟨by norm_num, ⟨⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, ⟨by norm_num, by norm_num, by omega⟩,
      by omega⟩, by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), ?_⟩
    obtain ⟨h16, h17, h18, hin, hz⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩, ?_, ?_, fun e he => absurd he (by simp [eN]),
      fun a ha => ?_⟩
    · simp only [Function.update_apply]; norm_num; exact h16
    · simp only [Function.update_apply]; norm_num; exact h17
    · simp only [Function.update_apply]; norm_num; exact h20
    · simp only [Function.update_apply]; norm_num; exact h30
    · simp only [Function.update_apply]; norm_num; exact h31
    · simp only [Function.update_apply]; norm_num; exact h32
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hin j hj
    · simp only [Function.update_apply]; norm_num; rw [offN_zero]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; simp [eN]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hz a (by omega)
  refine (SHT.seq a1 (SHT.seq a2 (SHT.seq a3 (SHT.seq a4 a5)))).mono ?_ (fun _ h => h) (by norm_num)
  rintro σ ⟨h16, h17, h18, hin, hz⟩
  exact ⟨h16, h17, h18, hin, hz⟩

noncomputable def PARc (J : ListQInstance) : ℕ := 30 + forCost J.I.n 1 (PVc (xL J))

theorem pvc_mono {s s' : ℕ} (h : s ≤ s') : PVc s ≤ PVc s' := by
  unfold PVc forCost; have := Nat.mul_le_mul_right (PKc + 4 + (1 + (1 + 2)) + 2) h; omega

theorem parse_ht (W : ℕ) (hW : BW J W) :
    SHT W (.seq INIT PARSE) (PreS (encListQ J)) (fun σ => PI J J.I.n σ ∧ σ 21 = J.I.n) (PARc J) := by
  have hW' := hW
  unfold BW at hW
  have hn := eN_le_xL J 0 (Nat.zero_le _)
  have hO : Ob J = Ab J + xL J := rfl
  have hb : base J = Ob J + xL J + 16 := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hnn : J.I.n ≤ J.I.n * J.I.n + 1 := by nlinarith
  have s2 := SHT.forL (W := W) (i := 21) (hi := .v 32) (body := PV) (P := PI J 0) J.I.n
    (PI J) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => h.upd J _ _ (by omega))
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.1.h32⟩)
    (fun j σ z h => h.upd J _ _ (by omega))
    (fun v hv => (pv_ht J W hW' v hv).cost_le (T' := PVc (xL J)) (pvc_mono (by
      have := offN_lt_xL J (v + 1) hv; rw [offN_succ] at this; omega)))
  refine (SHT.seq (init_ht J W hW') s2).mono (fun _ h => h) (fun _ h => h) ?_
  simp [PARc, Ex.size]

end

end KColoringFaster.ListBootstrap
end

section
open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def PUSH (e : Ex) : St := .seq (.wr (.v 38) e) (.asg 38 (.add (.v 38) (.c 1)))

def QS : St := .seq (.seq (.asg 36 (.v 33)) (.asg 37 (.rd (.v 36)))) (.asg 38 (.add (.v 20) (.c 1)))
def HDR : St := PUSH (.v 32)
def CPB : St := PUSH (.rd (.add (.add (.v 17) (.c 1)) (.v 21)))
def COPY : St := St.forL 21 (.mul (.v 32) (.v 32)) CPB
def EB1 : St := .seq (.asg 39 (.rd (.add (.v 30) (.v 21)))) (PUSH (.v 21))
def FQB : St := St.ifEq (.rd (.add (.add (.v 36) (.c 1)) (.v 22))) (.v 39) (.asg 40 (.c 1)) .skip
def FLG : St := .seq (.asg 40 (.c 0)) (.seq (St.forL 22 (.v 37) FQB) (PUSH (.v 40)))
def FFB : St := St.ifEq (.rd (.add (.v 30) (.v 22))) (.v 39) (.asg 41 (.c 0)) .skip
def FST : St := .seq (.asg 41 (.c 1)) (St.forL 22 (.v 21) FFB)
def SLOT : St := .seq (.asg 42 (.v 38)) (.seq (.asg 38 (.add (.v 38) (.c 1))) (.asg 43 (.c 0)))
def MJB : St := St.ifEq (.rd (.add (.v 31) (.v 22))) (.v 23)
  (St.ifEq (.rd (.add (.v 30) (.v 22))) (.v 39) (.asg 44 (.v 41)) .skip) .skip
def MUB : St := .seq (.asg 44 (.c 0)) (.seq (St.forL 22 (.v 34) MJB)
  (St.ifEq (.v 44) (.c 1) (.seq (PUSH (.v 23)) (.asg 43 (.add (.v 43) (.c 1)))) .skip))
def MEM : St := .seq (St.forL 23 (.v 32) MUB) (.wr (.v 42) (.v 43))
def EB : St := .seq EB1 (.seq FLG (.seq FST (.seq SLOT MEM)))
def ELOOP : St := St.forL 21 (.v 34) EB
def FIN : St := .wr (.v 20) (.sub (.sub (.v 38) (.v 20)) (.c 1))
def OUTP : St := .seq (.seq QS HDR) (.seq COPY (.seq (PUSH (.v 34)) (.seq ELOOP FIN)))
def BLD : St := .seq (.seq INIT PARSE) OUTP

section
variable (J : ListQInstance)

def Out (acc : List ℤ) (σ : ℕ → ℤ) : Prop :=
  σ 38 = base J + 1 + acc.length ∧ (∀ i, i < acc.length → σ (base J + 1 + i) = acc.getD i 0) ∧
    ∀ a, base J + 1 + acc.length ≤ a → σ a = 0

theorem Out.upd {acc : List ℤ} {σ : ℕ → ℤ} (h : Out J acc σ) (a : ℕ) (z : ℤ) (ha : a < 64)
    (h38 : a ≠ 38) : Out J acc (Function.update σ a z) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i hi => ?_, fun b hb' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1
  · rw [Function.update_of_ne (by omega)]; exact h2 i hi
  · rw [Function.update_of_ne (by omega)]; exact h3 b hb'

theorem Out.push {acc : List ℤ} {σ : ℕ → ℤ} (h : Out J acc σ) (z : ℤ) :
    Out J (acc ++ [z]) (Function.update (Function.update σ (base J + 1 + acc.length) z) 38
      ((base J + 1 + acc.length : ℕ) + 1)) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  obtain ⟨h1, h2, h3⟩ := h
  unfold Out
  simp only [List.length_append, List.length_singleton]
  refine ⟨by rw [Function.update_self]; push_cast; ring, fun i hi => ?_, fun b hb' => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge i acc.length with h' | h'
    · rw [Function.update_of_ne (by omega), h2 i h', List.getD_append _ _ _ _ h']
    · obtain rfl : i = acc.length := by omega
      rw [Function.update_self, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h3 b (by omega)

theorem Out.skip0 {acc : List ℤ} {σ : ℕ → ℤ} (h : Out J acc σ) :
    Out J (acc ++ [0]) (Function.update σ 38 ((base J + 1 + acc.length : ℕ) + 1)) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  obtain ⟨h1, h2, h3⟩ := h
  unfold Out
  simp only [List.length_append, List.length_singleton]
  refine ⟨by rw [Function.update_self]; push_cast; ring, fun i hi => ?_, fun b hb' => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge i acc.length with h' | h'
    · rw [h2 i h', List.getD_append _ _ _ _ h']
    · obtain rfl : i = acc.length := by omega
      rw [h3 _ le_rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; simp
  · rw [Function.update_of_ne (by omega)]; exact h3 b (by omega)

theorem getD_mid (p s : List ℤ) (a : ℤ) (i : ℕ) (h : p.length < i) :
    (p ++ [a] ++ s).getD i 0 = s.getD (i - p.length - 1) 0 := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), List.singleton_append,
    show i - p.length = (i - p.length - 1) + 1 by omega, List.getD_cons_succ]
  simp

theorem Out.set {p s : List ℤ} {σ : ℕ → ℤ} (h : Out J (p ++ [0] ++ s) σ) (c : ℤ) :
    Out J (p ++ [c] ++ s) (Function.update σ (base J + 1 + p.length) c) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  unfold Out at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.length_append, List.length_singleton] at h1 h2 h3 ⊢
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h1, fun i hi => ?_, fun b hb' => ?_⟩
  · rcases Nat.lt_trichotomy i p.length with h' | h' | h'
    · rw [Function.update_of_ne (by omega), h2 i hi, List.append_assoc, List.append_assoc,
        List.getD_append _ _ _ _ h', List.getD_append _ _ _ _ h']
    · subst h'
      rw [Function.update_self, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      simp
    · rw [Function.update_of_ne (by omega), h2 i hi, getD_mid _ _ _ _ h', getD_mid _ _ _ _ h']
  · rw [Function.update_of_ne (by omega)]; exact h3 b (by omega)

theorem push_ht (W : ℕ) (e : Ex) (R : (ℕ → ℤ) → Prop) (acc : List ℤ) (z : ℤ)
    (hR : ∀ σ a w, R σ → (a = 38 ∨ base J ≤ a) → R (Function.update σ a w))
    (he : ∀ σ, R σ → Out J acc σ → e.ok W σ ∧ e.eval σ = z) (hd : e.depth ≤ 15)
    (hW : base J + 1 + acc.length + 2 < 2 ^ W) :
    SHT W (PUSH e) (fun σ => R σ ∧ Out J acc σ) (fun σ => R σ ∧ Out J (acc ++ [z]) σ)
      (e.size + 6) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW
  have s1 : SHT W (.wr (.v 38) e) (fun σ => R σ ∧ Out J acc σ)
      (fun σ => R σ ∧ σ 38 = base J + 1 + acc.length ∧
        Out J (acc ++ [z]) (Function.update σ 38 ((base J + 1 + acc.length : ℕ) + 1))) (e.size + 2) := by
    apply (SHT.wr (by decide) hd _).mono (fun _ h => h) (fun _ h => h) (by simp [Ex.size]; omega)
    rintro σ ⟨hRσ, hO'⟩
    obtain ⟨hok, hev⟩ := he σ hRσ hO'
    have h38 := hO'.1
    simp only [Ex.ok, Ex.eval, h38, hev]
    refine ⟨by norm_num, hok, by omega, ?_⟩
    rw [show ((base J : ℤ) + 1 + (acc.length : ℤ)).toNat = base J + 1 + acc.length by omega]
    refine ⟨hR _ _ _ hRσ (Or.inr (by omega)), by rw [Function.update_of_ne (by omega), h38], ?_⟩
    exact hO'.push J z
  have s2 : SHT W (.asg 38 (.add (.v 38) (.c 1)))
      (fun σ => R σ ∧ σ 38 = base J + 1 + acc.length ∧
        Out J (acc ++ [z]) (Function.update σ 38 ((base J + 1 + acc.length : ℕ) + 1)))
      (fun σ => R σ ∧ Out J (acc ++ [z]) σ) 4 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hRσ, h38, hO'⟩
    simp only [Ex.ok, Ex.eval, h38]
    exact ⟨by norm_num, ⟨by norm_num, by simpa using hWn, by omega⟩, hR _ _ _ hRσ (Or.inl rfl), hO'⟩
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by omega)

def OC (σ : ℕ → ℤ) : Prop :=
  CB J σ ∧ σ 34 = NE J.I ∧ Arr J (NE J.I) σ ∧ σ 36 = iB J + offN J.I J.I.n ∧ σ 37 = J.Q.card

theorem OC.upd {σ : ℕ → ℤ} (h : OC J σ) (a : ℕ) (z : ℤ)
    (ha : (21 ≤ a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 34 ∧ a ≠ 36 ∧ a ≠ 37) ∨ base J ≤ a) :
    OC J (Function.update σ a z) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE : NE J.I < xL J := by have := eN_le_xL J J.I.n le_rfl; rw [NE_eq]; omega
  obtain ⟨hC, h34, hAr, h36, h37⟩ := h
  refine ⟨hC.upd J _ _ (by omega), ?_, hAr.upd J hNE.le _ _ (by omega), ?_, ?_⟩
  all_goals (rw [Function.update_of_ne (by omega)]; assumption)

def YB (L : ℕ) : ℕ := L * L + 5 * L + 5

theorem xq_adj (i : ℕ) (hi : i < J.I.n * J.I.n) :
    (encListQ J).getD (1 + i) 0 = (adjBits J.I.G).getD i 0 := by
  rw [xq_list J _ (by have := offN_mono J.I 0 J.I.n (Nat.zero_le _); rw [offN_zero] at this; omega),
    encList_eq, List.getD_append _ _ _ _ (by simp [length_adjBits]; omega), Nat.add_comm,
    List.getD_cons_succ]

theorem take_succ_getD (l : List ℤ) (i : ℕ) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def QSc : ℕ := 5
def HDRc : ℕ := 3 + 7

theorem qs_hdr_ht (W : ℕ) (hW : BW J W) :
    SHT W (.seq QS HDR) (fun σ => PI J J.I.n σ ∧ σ 21 = J.I.n)
      (fun σ => OC J σ ∧ Out J [(J.I.n : ℤ)] σ) (QSc + 4 + HDRc - 4 + 3) := by
  unfold BW at hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW
  have hoff := offN_lt_xL J J.I.n le_rfl
  have hNE : NE J.I < xL J := by have := eN_le_xL J J.I.n le_rfl; rw [NE_eq]; omega
  have q1 : SHT W (.asg 36 (.v 33)) (fun σ => PI J J.I.n σ ∧ σ 21 = J.I.n)
      (fun σ => PI J J.I.n σ ∧ σ 36 = iB J + offN J.I J.I.n) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, _⟩
    simp only [Ex.ok, Ex.eval]
    refine ⟨by norm_num, by norm_num, h.upd J _ _ (by omega), ?_⟩
    rw [Function.update_self, h.2.1]
  have q2 : SHT W (.asg 37 (.rd (.v 36))) (fun σ => PI J J.I.n σ ∧ σ 36 = iB J + offN J.I J.I.n)
      (fun σ => (PI J J.I.n σ ∧ σ 36 = iB J + offN J.I J.I.n) ∧ σ 37 = J.Q.card) 3 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, h36⟩
    have ev : σ ((iB J : ℤ) + (offN J.I J.I.n : ℤ)).toNat = J.Q.card := by
      rw [show ((iB J : ℤ) + (offN J.I J.I.n : ℤ)).toNat = iB J + offN J.I J.I.n by omega,
        h.1.hin _ (by rw [xL_eq]; omega), xq_qcard]
    simp only [Ex.ok, Ex.eval, h36]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨h.upd J _ _ (by omega), ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; push_cast; exact h36
    · rw [Function.update_self]; push_cast; exact ev
  have q3 : SHT W (.asg 38 (.add (.v 20) (.c 1)))
      (fun σ => (PI J J.I.n σ ∧ σ 36 = iB J + offN J.I J.I.n) ∧ σ 37 = J.Q.card)
      (fun σ => OC J σ ∧ Out J [] σ) 4 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨⟨hC, h33, h34, hAr, hZ⟩, h36⟩, h37⟩
    simp only [Ex.ok, Ex.eval, hC.h20]
    refine ⟨by norm_num, ⟨by norm_num, by simpa using hWn, by omega⟩,
      ⟨hC.upd J _ _ (Or.inl (by omega)), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega), h34, NE_eq]
    · rw [NE_eq] at hNE ⊢; exact hAr.upd J hNE.le _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h36
    · rw [Function.update_of_ne (by omega)]; exact h37
    · refine ⟨by rw [Function.update_self]; simp, fun i hi => absurd hi (by simp), fun a ha => ?_⟩
      simp only [List.length_nil, Nat.add_zero] at ha
      rw [Function.update_of_ne (by omega)]
      exact hZ a (by omega)
  have s1 := SHT.seq (SHT.seq q1 q2) q3
  have s2 := push_ht J W (.v 32) (OC J) [] (J.I.n : ℤ)
    (fun σ a w h ha => h.upd J a w (by omega))
    (fun σ h _ => ⟨show (16 : ℕ) ≤ 32 by norm_num, h.1.h32⟩) (by decide) (by simp; omega)
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by simp [QSc, HDRc, Ex.size])

noncomputable def Yh (i : ℕ) : List ℤ := (J.I.n : ℤ) :: (adjBits J.I.G).take i

theorem copy_ht (W : ℕ) (hW : BW J W) :
    SHT W COPY (fun σ => OC J σ ∧ Out J (Yh J 0) σ)
      (fun σ => (OC J σ ∧ Out J (Yh J (J.I.n * J.I.n)) σ) ∧ σ 21 = J.I.n * J.I.n)
      (forCost (J.I.n * J.I.n) 3 13) := by
  unfold BW at hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hn := eN_le_xL J 0 (Nat.zero_le _)
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hW
  have hsq : xL J + 10 ≤ 4 * (xL J + 4) * (xL J + 4) := by nlinarith
  have hlen : ∀ i, (Yh J i).length ≤ 1 + i := fun i => by
    simp only [Yh, List.length_cons, List.length_take]; omega
  have hlen' : ∀ i, i ≤ J.I.n * J.I.n → (Yh J i).length = 1 + i := fun i hi => by
    simp only [Yh, List.length_cons, List.length_take, length_adjBits]; omega
  refine SHT.forL (J.I.n * J.I.n) (fun i σ => OC J σ ∧ Out J (Yh J i) σ) (by norm_num)
    (by simp [Ex.depth]) (by omega)
    (fun σ ⟨h1, h2⟩ => ⟨h1.upd J _ _ (Or.inl (by omega)), h2.upd J _ _ (by omega) (by omega)⟩)
    (fun j σ _ ⟨h1, _⟩ => by
      have hm : ((J.I.n : ℤ) * J.I.n) = ((J.I.n * J.I.n : ℕ) : ℤ) := by push_cast; ring
      simp only [Ex.ok, Ex.eval, h1.1.h32, hm]
      exact ⟨⟨by norm_num, by norm_num, by omega⟩, trivial⟩)
    (fun j σ z ⟨h1, h2⟩ => ⟨h1.upd J _ _ (Or.inl (by omega)), h2.upd J _ _ (by omega) (by omega)⟩) ?_
  intro i hi
  have hp := push_ht J W (.rd (.add (.add (.v 17) (.c 1)) (.v 21))) (fun σ => OC J σ ∧ σ 21 = i)
    (Yh J i) ((adjBits J.I.G).getD i 0)
    (fun σ a w ⟨h, h21⟩ ha => ⟨h.upd J a w (by omega), by rw [Function.update_of_ne (by omega)]; exact h21⟩)
    (fun σ ⟨h, h21⟩ _ => by
      simp only [Ex.ok, Ex.eval, h.1.h17, h21]
      refine ⟨⟨⟨⟨by norm_num, by simpa using hWn, by omega⟩, by norm_num, by omega⟩, by omega⟩, ?_⟩
      rw [show ((iB J : ℤ) + 1 + (i : ℤ)).toNat = iB J + (1 + i) by omega, h.1.hin _ (by omega),
        xq_adj J i hi])
    (by decide) (by have := hlen i; omega)
  refine (hp.mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun σ h => ⟨⟨h.1.1, ?_⟩, h.1.2⟩) (by simp [Ex.size])).cost_le le_rfl
  have e : Yh J (i + 1) = Yh J i ++ [(adjBits J.I.G).getD i 0] := by
    simp only [Yh, take_succ_getD (adjBits J.I.G) i (by rw [length_adjBits]; exact hi), List.cons_append]
  rw [e]; exact h.2

end

end KColoringFaster.ListBootstrap
end


