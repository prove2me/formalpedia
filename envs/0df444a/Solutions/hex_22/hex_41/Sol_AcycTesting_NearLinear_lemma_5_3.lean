-- Prove2me | solution 1 for AcycTesting.NearLinear.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:48:09.290858+00:00
-- url     : https://prove2.me/submissions/16a3f32f-0d86-4348-b32e-b4242b96be01

import Mathlib
import Definitions.hex_cc.hex_5c.Def_AcycTesting_NearLinear_PermCores
import Definitions.hex_64.hex_01.Def_AcycTesting_NearLinear_Forests

set_option autoImplicit false

namespace AcycTesting.NearLinear

lemma rot_val {L : ℕ} (hL : 0 < L) (i : Fin L) :
    (finRotate L i).val = if i.val + 1 < L then i.val + 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [coe_finRotate]
  by_cases h : i = Fin.last n
  · subst h; simp
  · have : i.val < n := Fin.val_lt_last h
    rw [if_neg h, if_pos (by omega)]

lemma cycle_of_segment {E V : Type*} (ends : E → V × V) (L : ℕ) (hL : 1 ≤ L)
    (x : Fin L → V) (e : Fin L → E) (hx : Function.Injective x)
    (hj : ∀ i, ends (e i) = (x i, x (finRotate L i)) ∨ ends (e i) = (x (finRotate L i), x i))
    (h2 : L = 2 → ∀ i, e i ≠ e (finRotate L i)) :
    ∃ S : Finset E, IsWeakCycle ends S ∧ S.card ≤ L := by
  classical
  have he : Function.Injective e := by
    intro i k hik
    by_contra hne
    have hv : i.val ≠ k.val := fun h => hne (Fin.ext h)
    have hri := rot_val (by omega) i
    have hrk := rot_val (by omega) k
    rcases Nat.lt_or_ge L 3 with hL3 | hL3
    · interval_cases L
      · exact hne (Subsingleton.elim _ _)
      · apply h2 rfl i
        rw [hik]
        congr 1
        apply Fin.ext
        rw [hri]
        have := i.isLt; have := k.isLt
        split_ifs <;> omega
    · have key : ∀ a b c d : V, (ends (e i) = (a, b) ∨ ends (e i) = (b, a)) →
          (ends (e i) = (c, d) ∨ ends (e i) = (d, c)) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        intro a b c d h1 h2'
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> rw [h1] at h2' <;>
          simp only [Prod.mk.injEq] at h2' <;> tauto
      have hk := hj k
      rw [← hik] at hk
      rcases key _ _ _ _ (hj i) hk with ⟨h1, -⟩ | ⟨h1, h2'⟩
      · exact hv (congrArg Fin.val (hx h1))
      · have e1 := congrArg Fin.val (hx h1)
        have e2 := congrArg Fin.val (hx h2')
        rw [hrk] at e1; rw [hri] at e2
        have := i.isLt; have := k.isLt
        split_ifs at e1 e2 <;> omega
  refine ⟨Finset.univ.image e, ⟨L, x, e, ⟨hL, hx, he, hj⟩, by simp⟩, ?_⟩
  rw [Finset.card_image_of_injective _ he]
  simp

lemma exists_cycle_of_closed_walk {E V : Type*} (ends : E → V × V) (j : ℕ) (hj : 1 ≤ j)
    (y : Fin j → V) (f : Fin j → E)
    (hjoin : ∀ i, ends (f i) = (y i, y (finRotate j i)) ∨ ends (f i) = (y (finRotate j i), y i))
    (hred : 2 ≤ j → ∀ i, f i ≠ f (finRotate j i)) :
    ∃ S : Finset E, IsWeakCycle ends S ∧ S.card ≤ j := by
  classical
  by_cases hinj : Function.Injective y
  · exact cycle_of_segment ends j hj y f hinj hjoin (fun h => hred (by omega))
  have hj0 : 0 < j := by omega
  let Y : ℕ → V := fun n => y ⟨n % j, Nat.mod_lt _ hj0⟩
  let F : ℕ → E := fun n => f ⟨n % j, Nat.mod_lt _ hj0⟩
  have hYlt : ∀ n (h : n < j), Y n = y ⟨n, h⟩ := fun n h => by
    simp only [Y]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h)
  have hFlt : ∀ n (h : n < j), F n = f ⟨n, h⟩ := fun n h => by
    simp only [F]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h)
  have hrotn : ∀ n (h : n < j), finRotate j ⟨n, h⟩ = ⟨(n + 1) % j, Nat.mod_lt _ hj0⟩ := by
    intro n h
    apply Fin.ext
    rw [rot_val hj0]
    simp only
    split_ifs with h1
    · rw [Nat.mod_eq_of_lt h1]
    · have : n + 1 = j := by omega
      rw [this, Nat.mod_self]
  have hJ : ∀ n, n < j → (ends (F n) = (Y n, Y (n + 1)) ∨ ends (F n) = (Y (n + 1), Y n)) := by
    intro n hn
    have := hjoin ⟨n, hn⟩
    rw [hrotn n hn] at this
    rw [hFlt n hn, hYlt n hn]
    exact this
  -- a repeated vertex
  have hP : ∃ L, 1 ≤ L ∧ ∃ p, p + L < j ∧ Y p = Y (p + L) := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · refine ⟨b.val - a.val, by omega, a.val, by omega, ?_⟩
      rw [hYlt _ a.isLt, show a.val + (b.val - a.val) = b.val by omega, hYlt _ b.isLt]
      exact hab
    · refine ⟨a.val - b.val, by omega, b.val, by omega, ?_⟩
      rw [hYlt _ b.isLt, show b.val + (a.val - b.val) = a.val by omega, hYlt _ a.isLt]
      exact hab.symm
  let L := Nat.find hP
  obtain ⟨hL1, p, hpL, hYp⟩ := Nat.find_spec hP
  have hmin : ∀ L', L' < L → ¬ (1 ≤ L' ∧ ∃ p, p + L' < j ∧ Y p = Y (p + L')) :=
    fun L' h => Nat.find_min hP h
  let x : Fin L → V := fun i => Y (p + i)
  let e : Fin L → E := fun i => F (p + i)
  have hx : Function.Injective x := by
    intro i i' hii'
    by_contra hne
    have hv : i.val ≠ i'.val := fun h => hne (Fin.ext h)
    have := i.isLt; have := i'.isLt
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · apply hmin (i'.val - i.val) (by omega)
      refine ⟨by omega, p + i.val, by omega, ?_⟩
      simp only [x] at hii'
      rw [show p + i.val + (i'.val - i.val) = p + i'.val by omega]
      exact hii'
    · apply hmin (i.val - i'.val) (by omega)
      refine ⟨by omega, p + i'.val, by omega, ?_⟩
      simp only [x] at hii'
      rw [show p + i'.val + (i.val - i'.val) = p + i.val by omega]
      exact hii'.symm
  have hxrot : ∀ i : Fin L, x (finRotate L i) = Y (p + i.val + 1) := by
    intro i
    simp only [x]
    rw [rot_val (by omega)]
    split_ifs with h
    · rfl
    · have : i.val + 1 = L := by have := i.isLt; omega
      rw [add_zero, add_assoc, this]
      exact hYp
  obtain ⟨S, hS, hcard⟩ := cycle_of_segment ends L hL1 x e hx (fun i => by
      rw [hxrot]
      exact hJ (p + i.val) (by have := i.isLt; omega)) (by
      intro hL2 i
      have hrv := rot_val (show 0 < L by omega) i
      have hi := i.isLt
      simp only [e]
      have h2j : 2 ≤ j := by omega
      intro heq
      -- consecutive positions inside the walk
      have hcons : ∀ n, n + 1 < j → F n ≠ F (n + 1) := by
        intro n hn
        rw [hFlt n (by omega), hFlt (n + 1) hn]
        have := hred h2j ⟨n, by omega⟩
        rw [hrotn n (by omega)] at this
        have hfe : (⟨(n + 1) % j, Nat.mod_lt _ hj0⟩ : Fin j) = ⟨n + 1, hn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hfe] at this
        exact this
      split_ifs at hrv with hc
      · have : (finRotate L i).val = i.val + 1 := hrv
        rw [this] at heq
        exact hcons (p + i.val) (by omega) (by rw [heq]; ring_nf)
      · have : (finRotate L i).val = 0 := hrv
        rw [this] at heq
        have hi1 : i.val = 1 := by omega
        rw [hi1] at heq
        exact hcons p (by omega) heq.symm)
  exact ⟨S, hS, hcard.trans (by omega)⟩

lemma shared_vertex {X : Type*} {W : ℕ} (ρ : CoreMaps X) (hloop : ∀ z a, ρ a z ≠ z)
    (o1 o2 : (ZMod W × X) × Fin 32) (h12 : o1.1.2 = o2.1.2) (ha : o1.2 = o2.2) (hne : o1 ≠ o2)
    (v : ZMod W × X) (h1 : v = o1.1 ∨ v = (o1.1.1 + 1, ρ o1.2 o1.1.2))
    (h2 : v = o2.1 ∨ v = (o2.1.1 + 1, ρ o2.2 o2.1.2)) : False := by
  obtain ⟨⟨l1, z1⟩, a1⟩ := o1
  obtain ⟨⟨l2, z2⟩, a2⟩ := o2
  simp only at h12 ha h1 h2
  subst h12 ha
  have hl : l1 ≠ l2 := fun h => hne (by rw [h])
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2
  · exact hl h2.1
  · exact hloop _ _ h2.2.symm
  · exact hloop _ _ h2.2
  · exact hl (add_right_cancel h2.1)

lemma cover_girth {X : Type*} (ρ : CoreMaps X) (γ : ℕ) (hgirth : CoreGirthGT ρ γ) (W : ℕ)
    [NeZero W] : CoreGirthGT (coverMaps ρ W) γ := by
  classical
  intro S hS
  obtain ⟨j, x, e, ⟨hj, hx, he, hends⟩, hSe⟩ := hS
  have hSeq : S = Finset.univ.image e := by
    ext o
    rw [← Finset.mem_coe, hSe]
    simp
  have hcard : S.card = j := by
    rw [hSeq, Finset.card_image_of_injective _ he]; simp
  rw [hcard]
  by_contra hle
  have hbase : ∃ S' : Finset (X × Fin 32), IsWeakCycle (coreEnds ρ) S' ∧ S'.card ≤ j := by
    by_cases hloop : ∃ z a, ρ a z = z
    · obtain ⟨z, a, hz⟩ := hloop
      refine ⟨{(z, a)}, ⟨1, fun _ => z, fun _ => (z, a), ⟨le_rfl,
        fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
        fun _ => Or.inl (by simp [coreEnds, hz])⟩, by simp⟩, by simp; omega⟩
    · have hloop' : ∀ z a, ρ a z ≠ z := fun z a h => hloop ⟨z, a, h⟩
      apply exists_cycle_of_closed_walk (coreEnds ρ) j hj (fun i => (x i).2)
        (fun i => ((e i).1.2, (e i).2))
      · intro i
        rcases hends i with h | h <;> simp only [coreEnds, coverMaps, Prod.mk.injEq] at h ⊢
        · left; exact ⟨by rw [h.1], by rw [← h.2]⟩
        · right; exact ⟨by rw [h.1], by rw [← h.2]⟩
      · intro h2 i heq
        simp only [Prod.mk.injEq] at heq
        have hri : finRotate j i ≠ i := by
          intro h
          have hr := rot_val (by omega) i
          rw [h] at hr
          have := i.isLt
          split_ifs at hr <;> omega
        have hne : e i ≠ e (finRotate j i) := fun h => hri (he h).symm
        apply shared_vertex ρ hloop' (e i) (e (finRotate j i)) heq.1 heq.2 hne (x (finRotate j i))
        · rcases hends i with h | h <;> simp only [coreEnds, coverMaps, Prod.mk.injEq] at h
          · right; rw [← h.2]
          · left; rw [h.1]
        · rcases hends (finRotate j i) with h | h <;>
            simp only [coreEnds, coverMaps, Prod.mk.injEq] at h
          · left; rw [h.1]
          · right; rw [← h.2]
  obtain ⟨S', hS', hc'⟩ := hbase
  have := hgirth S' hS'
  omega

theorem lemma_5_3' {X : Type*} [Fintype X] (ρ : CoreMaps X) (hρ : IsPermCore ρ) (T : ℕ)
    (hT : Fintype.card X = T) (γ : ℕ) (hgirth : CoreGirthGT ρ γ) (W : ℕ) [NeZero W] :
    IsPermCore (coverMaps ρ W) ∧
      Fintype.card (ZMod W × X) = T * W ∧
      CoreGirthGT (coverMaps ρ W) γ ∧
      Function.Bijective (layerShift (X := X) W) ∧
      ∀ (a : Fin 32) (y : ZMod W × X),
        coverMaps ρ W a (layerShift W y) = layerShift W (coverMaps ρ W a y) := by
  refine ⟨fun a => ?_, ?_, cover_girth ρ γ hgirth W, ?_, fun a y => rfl⟩
  · have : coverMaps ρ W a = Prod.map (fun i => i + 1) (ρ a) := rfl
    rw [this]
    exact Function.Bijective.prodMap (Equiv.addRight (1 : ZMod W)).bijective (hρ a)
  · rw [Fintype.card_prod, ZMod.card, hT, mul_comm]
  · have : layerShift (X := X) W = Prod.map (fun i => i + 1) id := rfl
    rw [this]
    exact Function.Bijective.prodMap (Equiv.addRight (1 : ZMod W)).bijective Function.bijective_id

end AcycTesting.NearLinear

open AcycTesting.NearLinear in
theorem solution {X : Type*} [Fintype X] (ρ : CoreMaps X) (hρ : IsPermCore ρ) (T : ℕ)
    (hT : Fintype.card X = T) (γ : ℕ) (hgirth : CoreGirthGT ρ γ) (W : ℕ) [NeZero W] :
    IsPermCore (coverMaps ρ W) ∧
      Fintype.card (ZMod W × X) = T * W ∧
      CoreGirthGT (coverMaps ρ W) γ ∧
      Function.Bijective (layerShift (X := X) W) ∧
      ∀ (a : Fin 32) (y : ZMod W × X),
        coverMaps ρ W a (layerShift W y) = layerShift W (coverMaps ρ W a y) :=
  lemma_5_3' ρ hρ T hT γ hgirth W

#print axioms solution
