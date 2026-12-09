-- Prove2me | solution 1 for Cycbp.orderk_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:19:52.133631+00:00
-- url     : https://prove2.me/submissions/6dfb6e50-3c41-49b9-b6d6-bc870da4c40d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_cf.hex_a1.Thm_Cycbp_cycle_path_ends
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_26.hex_22.Thm_Cycbp_JJ_top_half
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Int.ModEq

open SimpleGraph
open Cycbp

universe u v

lemma aux_step_mono {V : Type u} {k : Nat} {G H : SimpleGraph V} (h : G ≤ H) :
    step k G ≤ step k H := by
  intro a b hab
  rcases hab with hab | ⟨hne, p, hp, hl⟩
  · exact Or.inl (h hab)
  · exact Or.inr ⟨hne, p.mapLe h, hp.mapLe h, by rw [Walk.length_mapLe]; exact hl⟩

lemma aux_le_step {V : Type u} {k : Nat} (G : SimpleGraph V) : G ≤ step k G := by
  intro a b hab
  exact Or.inl hab

lemma aux_proc_succ {V : Type u} {k : Nat} (G : SimpleGraph V) (i : Nat) :
    proc k G (i + 1) = step k (proc k G i) := by
  simp [proc, Function.iterate_succ_apply']

lemma aux_proc_one {V : Type u} {k : Nat} (G : SimpleGraph V) :
    proc k G 1 = step k G := by
  simp [proc]

lemma aux_proc_add {V : Type u} {k : Nat} (G : SimpleGraph V) (i j : Nat) :
    proc k G (i + j) = proc k (proc k G i) j := by
  simp only [proc]
  rw [add_comm i j, Function.iterate_add_apply]

lemma aux_proc_mono {V : Type u} {k : Nat} {G H : SimpleGraph V} (h : G ≤ H) (i : Nat) :
    proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [aux_proc_succ, aux_proc_succ]
    exact aux_step_mono ih

lemma aux_proc_map {V : Type u} {W : Type v} (f : V ↪ W) (G : SimpleGraph V) (k i : Nat) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => simp [proc]
  | succ i ih =>
    rw [aux_proc_succ, aux_proc_succ, ih, step_map]

lemma aux_map_inj {V : Type u} {W : Type v} (f : V ↪ W) {G H : SimpleGraph V}
    (heq : G.map f = H.map f) : G = H := by
  have key : ∀ {A B : SimpleGraph V}, A.map f ≤ B.map f → A ≤ B := by
    intro A B hle a b hab
    have h1 : (A.map f).Adj (f a) (f b) := by
      rw [map_adj]
      exact ⟨a, b, hab, rfl, rfl⟩
    have h2 := hle h1
    rw [map_adj] at h2
    obtain ⟨a', b', hab', ha, hb⟩ := h2
    have ea : a' = a := f.injective ha
    have eb : b' = b := f.injective hb
    subst ea; subst eb
    exact hab'
  exact le_antisymm (key (le_of_eq heq)) (key (le_of_eq heq.symm))

lemma aux_runTime_map {V : Type u} {W : Type v} (e : V ≃ W) (G : SimpleGraph V) (k : Nat) :
    runTime k (G.map e.toEmbedding) = runTime k G := by
  have hset : {i | proc k (G.map e.toEmbedding) i = proc k (G.map e.toEmbedding) (i + 1)}
      = {i | proc k G i = proc k G (i + 1)} := by
    ext i
    simp only [Set.mem_setOf_eq, aux_proc_map]
    exact ⟨fun h => aux_map_inj e.toEmbedding h, fun h => by rw [h]⟩
  unfold runTime
  rw [hset]

lemma aux_runTime_le_of_stable {V : Type u} {k : Nat} {G : SimpleGraph V} {m : Nat}
    (h : proc k G m = proc k G (m + 1)) : runTime k G ≤ m :=
  Nat.sInf_le h

lemma aux_step_top {V : Type u} {k : Nat} : step k (⊤ : SimpleGraph V) = ⊤ := by
  ext x y
  show ((⊤ : SimpleGraph V).Adj x y ∨ (x ≠ y ∧ HasKPath (⊤ : SimpleGraph V) k x y))
    ↔ (⊤ : SimpleGraph V).Adj x y
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact (top_adj x y).mpr h
  · intro h
    exact Or.inl h

lemma aux_eq_top_of_map_eq_top {V : Type u} {W : Type v} (e : V ≃ W) {G : SimpleGraph V}
    (h : G.map e.toEmbedding = ⊤) : G = ⊤ := by
  ext x y
  constructor
  · intro hab
    exact (top_adj x y).mpr (G.ne_of_adj hab)
  · intro hxy
    have hne : x ≠ y := (top_adj x y).mp hxy
    have h1 : (G.map e.toEmbedding).Adj (e x) (e y) := by
      rw [h]
      exact (top_adj _ _).mpr (fun he => hne (e.injective he))
    rw [map_adj] at h1
    obtain ⟨x', y', hxy', hx, hy⟩ := h1
    have ex : x' = x := e.injective hx
    have ey : y' = y := e.injective hy
    subst ex; subst ey
    exact hxy'

lemma aux_int_eq_of_modEq_of_mem {x y k : Int} (h : Int.ModEq k x y)
    (hx0 : 0 ≤ x) (hxk : x < k) (hy0 : 0 ≤ y) (hyk : y < k) : x = y := by
  have h2 : x % k = y % k := h
  rwa [Int.emod_eq_of_lt hx0 hxk, Int.emod_eq_of_lt hy0 hyk] at h2

lemma aux_cv_modEq {k : Nat} (hk : 0 < k) (t : Int) :
    Int.ModEq (k : Int) (((cv hk t).val : Nat) : Int) t := by
  rw [cv_val]
  exact Int.emod_emod t (k : Int)

lemma aux_fin_eq_of_modEq_val {k : Nat} {u v : Fin k}
    (h : Int.ModEq (k : Int) (u.val : Int) (v.val : Int)) : u = v := by
  apply Fin.ext
  have hu0 : (0 : Int) ≤ (u.val : Int) := by positivity
  have huk : (u.val : Int) < (k : Int) := by exact_mod_cast u.isLt
  have hv0 : (0 : Int) ≤ (v.val : Int) := by positivity
  have hvk : (v.val : Int) < (k : Int) := by exact_mod_cast v.isLt
  exact_mod_cast aux_int_eq_of_modEq_of_mem h hu0 huk hv0 hvk

/-- Forward circular adjacency on `Fin k`: `v` is one step after `u` around the cycle. -/
def auxCycAdj {k : Nat} (u v : Fin k) : Prop :=
  ((v.val : Int) - (u.val : Int)) % (k : Int) = 1

lemma aux_cycAdj_cases {k : Nat} (hk : 0 < k) {u v : Fin k} (h : auxCycAdj u v) :
    v.val = u.val + 1 ∨ (u.val = k - 1 ∧ v.val = 0) := by
  unfold auxCycAdj at h
  by_cases h1 : (0 : Int) ≤ (v.val : Int) - (u.val : Int)
  · left
    have hlt : (v.val : Int) - (u.val : Int) < (k : Int) := by
      have hv := v.isLt; have hu := u.isLt; omega
    rw [Int.emod_eq_of_lt h1 hlt] at h
    omega
  · right
    have hlt0 : (v.val : Int) - (u.val : Int) < 0 := by omega
    have hge : (-(k : Int)) < (v.val : Int) - (u.val : Int) := by
      have hv := v.isLt; have hu := u.isLt; omega
    have hmod : ((v.val : Int) - (u.val : Int) + (k : Int)) % (k : Int)
        = ((v.val : Int) - (u.val : Int)) % (k : Int) := by
      have := Int.add_mul_emod_self_left ((v.val : Int) - (u.val : Int)) (k : Int) 1
      simpa using this
    rw [h] at hmod
    have hmem0 : (0 : Int) ≤ (v.val : Int) - (u.val : Int) + (k : Int) := by omega
    have hmemk : (v.val : Int) - (u.val : Int) + (k : Int) < (k : Int) := by omega
    rw [Int.emod_eq_of_lt hmem0 hmemk] at hmod
    have hv := v.isLt; have hu := u.isLt
    omega

lemma aux_cycAdj_of_succ {k : Nat} (hk : 2 ≤ k) {u v : Fin k} (h : v.val = u.val + 1) :
    auxCycAdj u v := by
  unfold auxCycAdj
  have h1 : ((v.val : Int) - (u.val : Int)) = 1 := by omega
  rw [h1]
  exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hk)

lemma aux_cycAdj_of_wrap {k : Nat} (hk : 2 ≤ k) {u v : Fin k}
    (h : u.val = k - 1 ∧ v.val = 0) : auxCycAdj u v := by
  unfold auxCycAdj
  have h1 : ((v.val : Int) - (u.val : Int)) = 1 - (k : Int) := by
    have hu := u.isLt; omega
  rw [h1]
  have hmod : (1 - (k : Int)) % (k : Int) = (1 : Int) % (k : Int) := by
    have hme : Int.ModEq (k : Int) (1 - (k : Int)) 1 := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact hme
  rw [hmod]
  exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hk)

lemma aux_cycAdj_ne {k : Nat} {u v : Fin k} (h : auxCycAdj u v) : u ≠ v := by
  intro heq
  subst heq
  unfold auxCycAdj at h
  simp at h

lemma aux_Jg_adj_cases {k j : Nat} {x y : Fin k} (h : (Jg k j).Adj x y) :
    x ≠ y ∧ (auxCycAdj x y ∨ auxCycAdj y x ∨ (x.val = 0 ∧ y.val = j)
      ∨ (x.val = j ∧ y.val = 0)) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, h2⟩

lemma aux_Jg_one_adj {k : Nat} (hk : 2 ≤ k) {x y : Fin k} :
    (Jg k 1).Adj x y ↔ auxCycAdj x y ∨ auxCycAdj y x := by
  constructor
  · intro h
    obtain ⟨-, hc | hc | hc | hc⟩ := aux_Jg_adj_cases h
    · exact Or.inl hc
    · exact Or.inr hc
    · exact Or.inl (aux_cycAdj_of_succ hk (by omega))
    · exact Or.inr (aux_cycAdj_of_succ hk (by omega))
  · intro h
    rcases h with h | h
    · exact ⟨aux_cycAdj_ne h, Or.inl h⟩
    · exact ⟨fun he => aux_cycAdj_ne h he.symm, Or.inr (Or.inl h)⟩

/-- Rotation of `Fin k` by `-a`, built from `cv`. -/
def auxRot {k : Nat} (hk : 0 < k) (a : Fin k) : Fin k ≃ Fin k where
  toFun z := cv hk ((z.val : Int) - (a.val : Int))
  invFun z := cv hk ((z.val : Int) + (a.val : Int))
  left_inv z := by
    apply aux_fin_eq_of_modEq_val
    show Int.ModEq (k : Int)
      ((((cv hk ((((cv hk ((z.val : Int) - (a.val : Int))).val : Nat) : Int)
        + (a.val : Int))).val : Nat) : Int)) (z.val : Int)
    exact (aux_cv_modEq hk _).trans ((aux_cv_modEq hk _).add_right (a.val : Int) |>.trans (by
      unfold Int.ModEq
      rw [sub_add_cancel]))
  right_inv z := by
    apply aux_fin_eq_of_modEq_val
    show Int.ModEq (k : Int)
      ((((cv hk ((((cv hk ((z.val : Int) + (a.val : Int))).val : Nat) : Int)
        - (a.val : Int))).val : Nat) : Int)) (z.val : Int)
    exact (aux_cv_modEq hk _).trans ((aux_cv_modEq hk _).add_right (-(a.val : Int)) |>.trans (by
      unfold Int.ModEq
      rw [show ((z.val : Int) + (a.val : Int)) + (-(a.val : Int)) = (z.val : Int) by ring]))

lemma auxRot_apply {k : Nat} (hk : 0 < k) (a z : Fin k) :
    (auxRot hk a) z = cv hk ((z.val : Int) - (a.val : Int)) := rfl

lemma auxRot_symm_apply {k : Nat} (hk : 0 < k) (a z : Fin k) :
    (auxRot hk a).symm z = cv hk ((z.val : Int) + (a.val : Int)) := rfl

lemma auxRot_modEq {k : Nat} (hk : 0 < k) (a z : Fin k) :
    Int.ModEq (k : Int) (((auxRot hk a) z).val : Int) ((z.val : Int) - (a.val : Int)) :=
  aux_cv_modEq hk _

lemma auxRot_symm_modEq {k : Nat} (hk : 0 < k) (a z : Fin k) :
    Int.ModEq (k : Int) (((auxRot hk a).symm z).val : Int) ((z.val : Int) + (a.val : Int)) :=
  aux_cv_modEq hk _

lemma auxRot_cv_modEq {k : Nat} (hk : 0 < k) (a : Fin k) (t : Int) :
    Int.ModEq (k : Int) (((auxRot hk a) (cv hk t)).val : Int) (t - (a.val : Int)) :=
  (aux_cv_modEq hk _).trans ((aux_cv_modEq hk t).sub_right (a.val : Int))

lemma aux_cycAdj_rot_symm {k : Nat} (hk : 0 < k) (a x y : Fin k) :
    auxCycAdj ((auxRot hk a).symm x) ((auxRot hk a).symm y) ↔ auxCycAdj x y := by
  have hdiff : Int.ModEq (k : Int)
      ((((auxRot hk a).symm y).val : Int) - (((auxRot hk a).symm x).val : Int))
      ((y.val : Int) - (x.val : Int)) := by
    have h := (auxRot_symm_modEq hk a y).sub (auxRot_symm_modEq hk a x)
    refine h.trans ?_
    unfold Int.ModEq
    rw [show ((y.val : Int) + (a.val : Int)) - ((x.val : Int) + (a.val : Int))
      = (y.val : Int) - (x.val : Int) by ring]
  unfold auxCycAdj
  rw [hdiff.eq]

theorem solution {k : Nat} {V : Type u} [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1)
    (G : SimpleGraph V) (hV : Fintype.card V = k) : runTime k G ≤ (k + 1) / 2 := by
  classical
  have hkpos : 0 < k := by omega
  by_cases hHam : ∃ x y, HasKPath G k x y
  · obtain ⟨x, y, p, hp, hl⟩ := hHam
    have hlen : p.length = k - 1 := by omega
    let σfun : Fin k → V := fun i => p.getVert i.val
    have hσinj : Function.Injective σfun := by
      intro i1 i2 h
      apply Fin.ext
      exact hp.getVert_injOn (show i1.val ≤ p.length by have := i1.isLt; omega)
        (show i2.val ≤ p.length by have := i2.isLt; omega) h
    have hσsurj : Function.Surjective σfun := by
      have hcard : p.support.toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
        exact hl
      have hcov : p.support.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard, hV]
      intro v
      have hv : v ∈ p.support := by
        have hv1 : v ∈ p.support.toFinset := by
          rw [hcov]
          exact Finset.mem_univ v
        rwa [List.mem_toFinset] at hv1
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      exact ⟨⟨i, by omega⟩, hi_eq⟩
    let σe : Fin k ≃ V := Equiv.ofBijective σfun ⟨hσinj, hσsurj⟩
    let H : SimpleGraph (Fin k) := G.map σe.symm.toEmbedding
    have hσe_apply : ∀ i : Fin k, σe i = p.getVert i.val := fun i => rfl
    have hRun : runTime k H = runTime k G := aux_runTime_map σe.symm G k
    have hHAdj : ∀ a b : Fin k, H.Adj a b ↔ G.Adj (σe a) (σe b) := by
      intro a b
      constructor
      · intro h
        have h' : (G.map σe.symm.toEmbedding).Adj a b := h
        rw [map_adj] at h'
        obtain ⟨a', b', hab, ha, hb⟩ := h'
        have e1 : σe a = a' := by
          rw [← ha]
          exact Equiv.apply_symm_apply σe a'
        have e2 : σe b = b' := by
          rw [← hb]
          exact Equiv.apply_symm_apply σe b'
        rw [e1, e2]
        exact hab
      · intro h
        have h' : (G.map σe.symm.toEmbedding).Adj a b := by
          rw [map_adj]
          exact ⟨σe a, σe b, h, Equiv.symm_apply_apply σe a, Equiv.symm_apply_apply σe b⟩
        exact h'
    have hAdjH : ∀ i : Nat, ∀ hi : i + 1 < k, H.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
      intro i hi
      rw [hHAdj]
      simp only [hσe_apply]
      exact p.adj_getVert_succ (by omega)
    have hHamPathH : HasKPath H k ⟨0, hkpos⟩ ⟨k - 1, by omega⟩ := by
      apply IsPathFn.hasKPath (f := fun t : Nat => (⟨t % k, Nat.mod_lt t hkpos⟩ : Fin k))
      refine ⟨hkpos, ?_, ?_, ?_, ?_⟩
      · apply Fin.ext
        exact Nat.zero_mod k
      · apply Fin.ext
        exact Nat.mod_eq_of_lt (by omega)
      · intro i hi
        have e1 : (⟨i % k, Nat.mod_lt i hkpos⟩ : Fin k) = ⟨i, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(i + 1) % k, Nat.mod_lt (i + 1) hkpos⟩ : Fin k) = ⟨i + 1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        show H.Adj ⟨i % k, Nat.mod_lt i hkpos⟩ ⟨(i + 1) % k, Nat.mod_lt (i + 1) hkpos⟩
        rw [e1, e2]
        exact hAdjH i hi
      · intro i j hi hj hij
        have h2 := congrArg Fin.val hij
        change i % k = j % k at h2
        rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    have hWrap : (step k H).Adj ⟨k - 1, by omega⟩ ⟨0, hkpos⟩ :=
      Or.inr ⟨by
        intro he
        have h2 : k - 1 = 0 := congrArg Fin.val he
        omega, hHamPathH.symm⟩
    have hCycleS : ∀ u v : Fin k, auxCycAdj u v → (step k H).Adj u v := by
      intro u v h
      rcases aux_cycAdj_cases hkpos h with h1 | ⟨h1, h2⟩
      · have eu : u = ⟨u.val, u.isLt⟩ := (Fin.eta u u.isLt).symm
        have ev : v = ⟨u.val + 1, by have := v.isLt; omega⟩ := Fin.ext h1
        rw [eu, ev]
        exact aux_le_step H (hAdjH u.val (by have := v.isLt; omega))
      · have eu : u = ⟨k - 1, by omega⟩ := Fin.ext h1
        have ev : v = ⟨0, hkpos⟩ := Fin.ext h2
        rw [eu, ev]
        exact hWrap
    by_cases hChord : ∃ a b : Fin k, (step k H).Adj a b ∧ ¬auxCycAdj a b ∧ ¬auxCycAdj b a
    · obtain ⟨a, b, hab, hna, hnb⟩ := hChord
      set ρ := auxRot hkpos a with hρdef
      set j := (ρ b).val with hjdef
      have hρa : ρ a = ⟨0, hkpos⟩ := by
        have h1 : ρ a = cv hkpos (0 : Int) := by
          show cv hkpos ((a.val : Int) - (a.val : Int)) = cv hkpos 0
          rw [sub_self]
        rw [h1]
        apply Fin.ext
        have h2 := cv_val hkpos (0 : Int)
        rw [Int.zero_emod] at h2
        exact_mod_cast h2
      have hρb_ne_a : ρ b ≠ ρ a :=
        fun he => (step k H).ne_of_adj hab ((ρ.injective he).symm)
      have hρcv1 : ρ (cv hkpos ((a.val : Int) + 1)) = ⟨1, by omega⟩ := by
        apply aux_fin_eq_of_modEq_val
        refine (auxRot_cv_modEq hkpos a _).trans ?_
        unfold Int.ModEq
        rw [show ((a.val : Int) + 1) - (a.val : Int) = 1 by ring]
        rfl
      have hρcvk : ρ (cv hkpos ((a.val : Int) - 1)) = ⟨k - 1, by omega⟩ := by
        apply aux_fin_eq_of_modEq_val
        refine (auxRot_cv_modEq hkpos a _).trans ?_
        have h1 : Int.ModEq (k : Int) ((a.val : Int) - 1 - (a.val : Int)) (-1) := by
          unfold Int.ModEq
          rw [show (a.val : Int) - 1 - (a.val : Int) = -1 by ring]
        refine h1.trans ?_
        show Int.ModEq (k : Int) (-1) (((k - 1 : Nat)) : Int)
        rw [Int.modEq_iff_dvd]
        refine ⟨1, ?_⟩
        have hcast : (((k - 1 : Nat)) : Int) = (k : Int) - 1 := by omega
        rw [hcast]
        ring
      have hj0 : j ≠ 0 := by
        intro hj
        apply hρb_ne_a
        rw [hρa]
        exact Fin.ext hj
      have hj1 : j ≠ 1 := by
        intro hj
        apply hna
        have hρb1 : ρ b = ⟨1, by omega⟩ := Fin.ext hj
        have hb_eq : b = cv hkpos ((a.val : Int) + 1) :=
          ρ.injective (by rw [hρb1, hρcv1])
        rw [hb_eq]
        unfold auxCycAdj
        have hmod : Int.ModEq (k : Int)
            (((cv hkpos ((a.val : Int) + 1)).val : Int) - (a.val : Int)) 1 := by
          refine ((aux_cv_modEq hkpos _).sub_right (a.val : Int)).trans ?_
          unfold Int.ModEq
          rw [show ((a.val : Int) + 1) - (a.val : Int) = 1 by ring]
        rw [hmod.eq,
          Int.emod_eq_of_lt (by norm_num : (0 : Int) ≤ 1)
            (by exact_mod_cast (show 1 < k by omega))]
      have hjk1 : j ≠ k - 1 := by
        intro hj
        apply hnb
        have hρbk : ρ b = ⟨k - 1, by omega⟩ := Fin.ext hj
        have hb_eq : b = cv hkpos ((a.val : Int) - 1) :=
          ρ.injective (by rw [hρbk, hρcvk])
        rw [hb_eq]
        unfold auxCycAdj
        have hmod : Int.ModEq (k : Int)
            ((a.val : Int) - (((cv hkpos ((a.val : Int) - 1)).val : Int))) 1 := by
          refine ((Int.ModEq.refl (a.val : Int)).sub (aux_cv_modEq hkpos _)).trans ?_
          unfold Int.ModEq
          rw [show (a.val : Int) - ((a.val : Int) - 1) = 1 by ring]
        rw [hmod.eq,
          Int.emod_eq_of_lt (by norm_num : (0 : Int) ≤ 1)
            (by exact_mod_cast (show 1 < k by omega))]
      have hj2 : 2 ≤ j := by have := (ρ b).isLt; omega
      have hjk : j + 2 ≤ k := by have := (ρ b).isLt; omega
      have hJT : Jg k j ≤ (step k H).map ρ.toEmbedding := by
        intro x y hxy
        obtain ⟨hne, hc | hc | hc | hc⟩ := aux_Jg_adj_cases hxy
        · have hS : (step k H).Adj (ρ.symm x) (ρ.symm y) :=
            hCycleS _ _ ((aux_cycAdj_rot_symm hkpos a x y).mpr hc)
          rw [map_adj]
          exact ⟨ρ.symm x, ρ.symm y, hS,
            Equiv.apply_symm_apply ρ x, Equiv.apply_symm_apply ρ y⟩
        · have hS : (step k H).Adj (ρ.symm y) (ρ.symm x) :=
            hCycleS _ _ ((aux_cycAdj_rot_symm hkpos a y x).mpr hc)
          rw [map_adj]
          exact ⟨ρ.symm x, ρ.symm y, hS.symm,
            Equiv.apply_symm_apply ρ x, Equiv.apply_symm_apply ρ y⟩
        · obtain ⟨hx0, hyj⟩ := hc
          have hρx : ρ a = x := by
            rw [hρa]
            exact Fin.ext hx0.symm
          have hρy : ρ b = y := Fin.ext hyj.symm
          rw [map_adj]
          exact ⟨a, b, hab, hρx, hρy⟩
        · obtain ⟨hxj, hy0⟩ := hc
          have hρx : ρ b = x := Fin.ext hxj.symm
          have hρy : ρ a = y := by
            rw [hρa]
            exact Fin.ext hy0.symm
          rw [map_adj]
          exact ⟨b, a, hab.symm, hρx, hρy⟩
      have hTopJ : proc k (Jg k j) ((k - 1) / 2) = ⊤ := JJ_top_half hk5 hko hj2 hjk
      have hprocTop : proc k (step k H) ((k - 1) / 2) = ⊤ := by
        have hle : proc k (Jg k j) ((k - 1) / 2)
            ≤ proc k ((step k H).map ρ.toEmbedding) ((k - 1) / 2) :=
          aux_proc_mono hJT ((k - 1) / 2)
        rw [hTopJ, aux_proc_map] at hle
        have hmapTop : (proc k (step k H) ((k - 1) / 2)).map ρ.toEmbedding = ⊤ :=
          le_antisymm le_top hle
        exact aux_eq_top_of_map_eq_top ρ hmapTop
      have hm : 1 + (k - 1) / 2 = (k + 1) / 2 := by omega
      have hTopH : proc k H ((k + 1) / 2) = ⊤ := by
        rw [← hm, aux_proc_add, aux_proc_one]
        exact hprocTop
      have hStable : proc k H ((k + 1) / 2) = proc k H ((k + 1) / 2 + 1) := by
        rw [aux_proc_succ, hTopH, aux_step_top]
      have hle := aux_runTime_le_of_stable hStable
      rwa [hRun] at hle
    · have hNoChord : ∀ a b : Fin k, (step k H).Adj a b →
          auxCycAdj a b ∨ auxCycAdj b a := by
        intro a b hab
        by_cases hc : auxCycAdj a b ∨ auxCycAdj b a
        · exact hc
        · exfalso
          exact hChord ⟨a, b, hab, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
      have hSeq : step k H = Jg k 1 := by
        ext x y
        constructor
        · intro h
          exact (aux_Jg_one_adj (by omega)).mpr (hNoChord x y h)
        · intro h
          rcases (aux_Jg_one_adj (by omega)).mp h with hc | hc
          · exact hCycleS x y hc
          · exact (hCycleS y x hc).symm
      have hStableS : step k (step k H) = step k H := by
        ext x y
        constructor
        · intro h
          rcases h with h | ⟨hne, hp⟩
          · exact h
          · rw [hSeq] at hp
            obtain ⟨p, hpp, hl⟩ := hp
            have hfn : IsPathFn (Jg k 1) k p.getVert x y := by
              refine ⟨hkpos, p.getVert_zero, ?_, ?_, ?_⟩
              · have e : k - 1 = p.length := by omega
                rw [e]
                exact p.getVert_length
              · intro i hi
                exact p.adj_getVert_succ (by omega)
              · intro i j hi hj hij
                exact hpp.getVert_injOn (show i ≤ p.length by omega)
                  (show j ≤ p.length by omega) hij
            have hadj := cycle_path_ends (show 3 ≤ k by omega) hfn
            rwa [← hSeq] at hadj
        · intro h
          exact Or.inl h
      have hStable1 : proc k H 1 = proc k H (1 + 1) := by
        rw [aux_proc_succ H 1, aux_proc_one, hStableS]
      have hle1 := aux_runTime_le_of_stable hStable1
      have hle : runTime k H ≤ (k + 1) / 2 := hle1.trans (by omega)
      rwa [hRun] at hle
  · have hNo : ∀ x y, ¬HasKPath G k x y := fun x y h => hHam ⟨x, y, h⟩
    have hstep : step k G = G := by
      ext x y
      constructor
      · intro h
        rcases h with h | ⟨-, hp⟩
        · exact h
        · exact absurd hp (hNo x y)
      · intro h
        exact Or.inl h
    have hStable0 : proc k G 0 = proc k G (0 + 1) := by
      have e0 : proc k G 0 = G := rfl
      have e1 : proc k G (0 + 1) = step k G := aux_proc_one G
      rw [e0, e1, hstep]
    exact (aux_runTime_le_of_stable hStable0).trans (Nat.zero_le _)

