-- Prove2me | Definitions.hex_a7.hex_15.Def_KCF_GL_B
-- name    : KCF_GL_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:30.144271+00:00
-- url     : https://prove2.me/theorems/a715203f-3c3e-5ea6-b4ce-d32a1b25ed07
-- title:
--   From graphs to list instances: the preprocessing statement
-- statement:
--   A statement program that reads the encoding of a graph $G$ and writes the encoding of the list instance with all lists $\{0,\dots,k-1\}$ into memory, as the initial register file of a simulated machine, in time $O(k\,|\mathrm{enc}(G)|)$. Its Hoare triple is proved with explicit loop invariants for the copy loop and the per-vertex loops.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_bc.hex_4e.Def_KCF_GL_A

open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def gO (k : ℕ) (g : GraphInstance) (v : ℕ) : ℕ := gL g + v * (k + 1)

theorem gO_succ (k : ℕ) (g : GraphInstance) (v : ℕ) : gO k g (v + 1) = gO k g v + 1 + k := by
  unfold gO; ring

theorem gO_zero (k : ℕ) (g : GraphInstance) : gO k g 0 = gL g := by simp [gO]

theorem gO_le (k : ℕ) (g : GraphInstance) (v : ℕ) (hv : v ≤ g.n) : gO k g v ≤ gO k g g.n := by
  unfold gO; have := Nat.mul_le_mul_right (k + 1) hv; omega

def GBODY1 : St := .wr (.add (.add (.v 20) (.c 1)) (.v 21)) (.rd (.add (.v 17) (.v 21)))
def GINNER : St := .seq (.wr (.v 22) (.v 23)) (.asg 22 (.add (.v 22) (.c 1)))
def GBODY2 (k : ℕ) : St :=
  .seq (.seq (.wr (.v 22) (.c k)) (.asg 22 (.add (.v 22) (.c 1)))) (St.forL 23 (.c k) GINNER)
def GBUILD (k : ℕ) : St :=
  .seq (.asg 20 (.add (.v 18) (.c 16))) (.seq (St.forL 21 (.v 16) GBODY1)
    (.seq (.seq (.asg 22 (.add (.add (.v 20) (.c 1)) (.v 16))) (.asg 26 (.rd (.v 17))))
      (.seq (St.forL 21 (.v 26) (GBODY2 k)) (.wr (.v 20) (.sub (.sub (.v 22) (.v 20)) (.c 1))))))

section
variable (k : ℕ) (g : GraphInstance) (W : ℕ)

def GW : Prop := gB g + gO k g g.n + k + 10 < 2 ^ W

theorem gB_eq : gB g = 17 * gL g + 80 := by unfold gB inBase; ring

theorem n_le_gL : g.n ≤ gL g := by unfold gL; nlinarith

theorem gL_le_gO (v : ℕ) : gL g ≤ gO k g v := by unfold gO; omega

theorem body1_ht (hW : GW k g W) (j : ℕ) (hj : j < gL g) :
    SHT W GBODY1 (fun σ => (GF g σ ∧ GR k g j σ) ∧ σ 21 = j)
      (fun σ => (GF g σ ∧ GR k g (j + 1) σ) ∧ σ 21 = j) 10 := by
  unfold GW at hW
  have hB := gB_eq g
  have hLO := gL_le_gO k g g.n
  unfold GBODY1
  refine SHT.cost_le (SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth]) ?_) (by simp [Ex.size])
  rintro σ ⟨⟨⟨h16, h17, h18, h20, hin⟩, hR⟩, h21⟩
  have hiB : inBase (gL g) = 16 * gL g + 64 := rfl
  have ea : ((gB g : ℤ) + 1 + (j : ℤ)).toNat = gB g + 1 + j := by omega
  have ev : σ (((inBase (gL g) : ℤ) + (j : ℤ)).toNat) = (encList (listify k g)).getD j 0 := by
    rw [show ((inBase (gL g) : ℤ) + (j : ℤ)).toNat = inBase (gL g) + j by omega, hin j hj,
      gy_prefix k g j hj]
  simp only [Ex.ok, Ex.eval, h20, h21, h17]
  refine ⟨⟨⟨by norm_num, by omega, by omega⟩, by norm_num, by omega⟩,
    ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by omega, ?_⟩
  rw [ea, ev]
  refine ⟨⟨GF_upd g σ _ _ ⟨h16, h17, h18, h20, hin⟩ (by omega) (by omega), GR_write k g j σ hR⟩, ?_⟩
  rw [Function.update_of_ne (by omega)]; exact h21

def I3 (v w : ℕ) (σ : ℕ → ℤ) : Prop :=
  GF g σ ∧ σ 26 = g.n ∧ σ 21 = v ∧ σ 22 = gB g + 1 + (gO k g v + 1 + w) ∧ GR k g (gO k g v + 1 + w) σ

theorem inner_ht (hW : GW k g W) (v w : ℕ) (hv : v < g.n) (hw : w < k) :
    SHT W GINNER (fun σ => I3 k g v w σ ∧ σ 23 = w) (fun σ => I3 k g v (w + 1) σ ∧ σ 23 = w) 20 := by
  unfold GW at hW
  have hB := gB_eq g
  have hvO := gO_le k g (v + 1) hv
  rw [gO_succ] at hvO
  apply SHT.of_wp (by decide) _ (by decide)
  rintro σ ⟨⟨hF, h26, h21, h22, hR⟩, h23⟩
  have ea : (σ 22).toNat = gB g + 1 + (gO k g v + 1 + w) := by omega
  have ev : σ 23 = (encList (listify k g)).getD (gO k g v + 1 + w) 0 := by
    rw [h23, show gO k g v + 1 + w = gL g + v * (k + 1) + 1 + w from rfl, gy_col k g v w hv hw]
  simp only [GINNER, wp, Ex.ok, Ex.eval]
  refine ⟨by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  rw [ea, Function.update_of_ne (show (22 : ℕ) ≠ gB g + 1 + (gO k g v + 1 + w) by omega)]
  refine ⟨⟨by norm_num, by omega⟩, ?_⟩
  rw [ev]
  have hR' := GR_write k g _ σ hR
  have hF' := GF_upd g σ (gB g + 1 + (gO k g v + 1 + w)) ((encList (listify k g)).getD (gO k g v + 1 + w) 0) hF (by omega) (by omega)
  refine ⟨⟨GF_upd g _ 22 _ hF' (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h26
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h21
  · rw [Function.update_self, h22]; push_cast; ring
  · rw [show gO k g v + 1 + (w + 1) = gO k g v + 1 + w + 1 by ring]
    exact GR_upd_low k g _ _ 22 _ hR' (by omega)
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h23

def I2 (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  GF g σ ∧ σ 26 = g.n ∧ σ 22 = gB g + 1 + gO k g v ∧ GR k g (gO k g v) σ

def GC2 (k : ℕ) : ℕ := 10 + forCost k 1 20

theorem body2_ht (hW : GW k g W) (v : ℕ) (hv : v < g.n) :
    SHT W (GBODY2 k) (fun σ => I2 k g v σ ∧ σ 21 = v) (fun σ => I2 k g (v + 1) σ ∧ σ 21 = v)
      (GC2 k) := by
  have hW' := hW
  unfold GW at hW
  have hB := gB_eq g
  have hvO := gO_le k g (v + 1) hv
  rw [gO_succ] at hvO
  have h1 : SHT W (.seq (.wr (.v 22) (.c k)) (.asg 22 (.add (.v 22) (.c 1))))
      (fun σ => I2 k g v σ ∧ σ 21 = v) (I3 k g v 0) 10 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hF, h26, h22, hR⟩, h21⟩
    have ea : (σ 22).toNat = gB g + 1 + gO k g v := by omega
    have ev : (k : ℤ) = (encList (listify k g)).getD (gO k g v) 0 := by
      rw [show gO k g v = gL g + v * (k + 1) from rfl, gy_size k g v hv]
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, by simp; omega, by omega, by norm_num, ?_⟩
    rw [ea, Function.update_of_ne (show (22 : ℕ) ≠ gB g + 1 + gO k g v by omega)]
    refine ⟨⟨by norm_num, by omega⟩, ?_⟩
    rw [ev]
    have hR' := GR_write k g _ σ hR
    have hF' := GF_upd g σ (gB g + 1 + gO k g v) ((encList (listify k g)).getD (gO k g v) 0) hF (by omega) (by omega)
    refine ⟨GF_upd g _ 22 _ hF' (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h26
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h21
    · rw [Function.update_self, h22]; push_cast; ring
    · rw [Nat.add_zero]
      exact GR_upd_low k g _ _ 22 _ hR' (by omega)
  have h2 := SHT.forL (W := W) (i := 23) (hi := .c k) (body := GINNER) (P := I3 k g v 0) k
    (I3 k g v) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => ?_) (fun j σ _ _ => ⟨by simp [Ex.ok]; omega, by simp [Ex.eval]⟩) (fun j σ z h => ?_)
    (fun w hw => inner_ht k g W hW' v w hv hw)
  · refine (SHT.seq h1 h2).mono (fun σ h => h) ?_ (by simp [GC2, Ex.size])
    rintro σ ⟨⟨hF, h26, h21, h22, hR⟩, _⟩
    rw [← gO_succ] at hR
    refine ⟨⟨hF, h26, ?_, hR⟩, h21⟩
    rw [h22, gO_succ]; push_cast; ring
  · obtain ⟨hF, h26, h21, h22, hR⟩ := h
    exact ⟨GF_upd g σ 23 0 hF (by norm_num) (by norm_num), by rw [Function.update_of_ne (by norm_num)]; exact h26,
      by rw [Function.update_of_ne (by norm_num)]; exact h21,
      by rw [Function.update_of_ne (by norm_num)]; exact h22, GR_upd_low k g _ σ 23 0 hR (by omega)⟩
  · obtain ⟨hF, h26, h21, h22, hR⟩ := h
    exact ⟨GF_upd g σ 23 z hF (by norm_num) (by norm_num), by rw [Function.update_of_ne (by norm_num)]; exact h26,
      by rw [Function.update_of_ne (by norm_num)]; exact h21,
      by rw [Function.update_of_ne (by norm_num)]; exact h22, GR_upd_low k g _ σ 23 z hR (by omega)⟩

def GTB (k : ℕ) (g : GraphInstance) : ℕ := 20 + forCost (gL g) 1 10 + forCost g.n 1 (GC2 k)

theorem GBUILD_ht (hW : GW k g W) :
    SHT W (GBUILD k) (PreS (encGraph g)) (BuildPost (encList (listify k g)) (gB g)) (GTB k g) := by
  have hW' := hW
  unfold GW at hW
  have hB := gB_eq g
  have hLO := gL_le_gO k g g.n
  have hnL := n_le_gL g
  have hiB : inBase (gL g) = 16 * gL g + 64 := rfl
  have hlen := length_encGraph g
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW

  have s0 : SHT W (.asg 20 (.add (.v 18) (.c 16))) (PreS (encGraph g))
      (fun σ => GF g σ ∧ GR k g 0 σ) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨h16, h17, h18, hin, hz⟩
    rw [hlen] at h16 h17 h18 hin hz
    simp only [Ex.ok, Ex.eval, h18]
    refine ⟨by norm_num, ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | (norm_num; assumption) | assumption), by omega⟩, ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h16
    · rw [Function.update_of_ne (by norm_num)]; exact h17
    · rw [Function.update_of_ne (by norm_num)]; exact h18
    · rw [Function.update_self]; rw [hB]; push_cast; omega
    · rw [Function.update_of_ne (by omega)]; exact hin j hj
    · intro i hi; omega
    · intro a ha; rw [Function.update_of_ne (by omega)]; exact hz a (by omega)

  have s1 := SHT.forL (W := W) (i := 21) (hi := .v 16) (body := GBODY1)
    (P := fun σ => GF g σ ∧ GR k g 0 σ) (gL g) (fun j σ => GF g σ ∧ GR k g j σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, hR⟩ => ⟨GF_upd g σ 21 0 hF (by norm_num) (by norm_num), GR_upd_low k g 0 σ 21 0 hR (by omega)⟩)
    (fun j σ _ ⟨hF, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact hF.1⟩)
    (fun j σ z ⟨hF, hR⟩ => ⟨GF_upd g σ 21 z hF (by norm_num) (by norm_num), GR_upd_low k g j σ 21 z hR (by omega)⟩)
    (fun j hj => body1_ht k g W hW' j hj)

  have s23 : SHT W (.seq (.asg 22 (.add (.add (.v 20) (.c 1)) (.v 16))) (.asg 26 (.rd (.v 17))))
      (fun σ => (GF g σ ∧ GR k g (gL g) σ) ∧ σ 21 = gL g) (I2 k g 0) 9 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hF, hR⟩, _⟩
    obtain ⟨h16, h17, h18, h20, hin⟩ := hF
    simp only [wp, Ex.ok, Ex.eval, h16, h17, h20]
    refine ⟨by norm_num, ⟨⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | (norm_num; assumption) | assumption), by omega⟩, by norm_num, by omega⟩, by norm_num, ?_⟩
    rw [Function.update_of_ne (by norm_num)]
    simp only [Ex.eval, h17]
    refine ⟨⟨by norm_num, by omega⟩, ?_⟩
    have e0 : ((inBase (gL g) : ℕ) : ℤ).toNat = inBase (gL g) + 0 := by simp
    rw [e0, Function.update_of_ne (by omega), hin 0 (by unfold gL; omega), encGraph_zero]
    have hF : GF g σ := ⟨h16, h17, h18, h20, hin⟩
    refine ⟨GF_upd g _ 26 _ (GF_upd g σ 22 _ hF (by norm_num) (by norm_num)) (by norm_num) (by norm_num),
      by simp, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), Function.update_self, gO_zero]; try (push_cast; ring)
    · rw [gO_zero]
      exact GR_upd_low k g _ _ 26 _ (GR_upd_low k g _ σ 22 _ hR (by omega)) (by omega)

  have s4 := SHT.forL (W := W) (i := 21) (hi := .v 26) (body := GBODY2 k)
    (P := I2 k g 0) g.n (I2 k g) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, h26, h22, hR⟩ => ⟨GF_upd g σ 21 0 hF (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h26,
      by rw [Function.update_of_ne (by norm_num)]; exact h22, GR_upd_low k g _ σ 21 0 hR (by omega)⟩)
    (fun j σ _ ⟨_, h26, _, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h26⟩)
    (fun j σ z ⟨hF, h26, h22, hR⟩ => ⟨GF_upd g σ 21 z hF (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h26,
      by rw [Function.update_of_ne (by norm_num)]; exact h22, GR_upd_low k g _ σ 21 z hR (by omega)⟩)
    (fun v hv => body2_ht k g W hW' v hv)

  have s5 : SHT W (.wr (.v 20) (.sub (.sub (.v 22) (.v 20)) (.c 1)))
      (fun σ => I2 k g g.n σ ∧ σ 21 = g.n) (BuildPost (encList (listify k g)) (gB g)) 7 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨⟨h16, h17, h18, h20, hin⟩, h26, h22, hR1, hR2⟩, _⟩
    have hy := gy_length k g
    simp only [Ex.ok, Ex.eval, h20, h22]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | (norm_num; assumption) | assumption), by omega⟩, by omega, ?_⟩
    have ea : ((gB g : ℕ) : ℤ).toNat = gB g := by simp
    rw [ea]
    refine ⟨by rw [Function.update_of_ne (by omega)]; exact h20, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Function.update_self, hy]; unfold gO; push_cast; ring
    · rw [Function.update_of_ne (by omega)]
      exact hR1 j (by rw [hy] at hj; unfold gO; exact hj)
    · rw [Function.update_of_ne (by omega)]
      exact hR2 _ (by rw [hy] at hj; unfold gO at *; omega)
  refine (SHT.seq s0 (SHT.seq s1 (SHT.seq s23 (SHT.seq s4 s5)))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [GTB, Ex.size]; omega

end

end KColoringFaster.ListBootstrap


