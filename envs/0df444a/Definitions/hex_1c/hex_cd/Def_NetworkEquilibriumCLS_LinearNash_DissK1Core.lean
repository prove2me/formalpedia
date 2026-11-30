-- Prove2me | Definitions.hex_1c.hex_cd.Def_NetworkEquilibriumCLS_LinearNash_DissK1Core
-- name    : NetworkEquilibriumCLS_LinearNash_DissK1Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:04:08.512237+00:00
-- url     : https://prove2.me/theorems/1ccd2092-15a0-4011-bfaa-9eaf99974476
-- title:
--   Neighbourhood bookkeeping for the network $G_C$ (helper library)
-- statement:
--   Auxiliary facts about the weighted graph $G_C$ (`dissNet D`) built from a NOR circuit $D$ in the proof of Theorem 4.4.2 of Tscheuschner's dissertation.
--
--   For a colouring $c$ of the nodes, the core neighbourhood of a node $v$ is the list of pairs $(u,w)$ such that $\{u,v\}$ is an edge of $G_C$ of weight $w$, and the bias neighbourhood lists the gadget outputs feeding $v$. This library describes these lists region by region: it shows that the edge families $E_2,\dots,E_7$ live in disjoint index ranges (the input block, the gate block, the $u$-, $y$-, $z$- and $S_7$-blocks of each of the two copies $\kappa\in\{0,1\}$), so that the core neighbourhood of a node is the scaled neighbourhood inside the one family that touches it. In particular it computes the neighbourhoods of the $S_7$ nodes $\lambda^\kappa_k,\eta^\kappa_k,\theta^\kappa_k,\hat d^\kappa_k$, of the nodes $U^\kappa$, and reduces the $y/z$-chain nodes to the family $E_3\cup E_4$.
--
--   These are bookkeeping facts used by the proofs of Lemmas 4.4.3 and 4.4.6-4.4.8; they contain no theorem of the dissertation.
--
--   **Formalization Note** The file is a library of helper lemmas (namespace `K1C`); it is split off so that each piece compiles separately.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, pp. 106-118 (Lemmas 4.4.3-4.4.8: neighbourhoods of the nodes of $G_C$)

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace K1C

def bF (c : ℕ → Bool) (v : ℕ) (g : Gadget) : List (Bool × ℕ) :=
  (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
    (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), g.scale))

theorem biasNbr_eq (H : BNet) (c : ℕ → Bool) (v : ℕ) : H.biasNbr c v = H.G.flatMap (bF c v) := rfl

theorem fm_nil {α β : Type} (l : List α) (h : α → List β) (H : ∀ a ∈ l, h a = []) :
    l.flatMap h = [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, H b (by simp), ih (fun a ha => H a (by simp [ha]))]
    rfl

theorem fm_single {α β : Type} (l : List α) (h : α → List β) (a : α) (x : List β)
    (hn : l.Nodup) (ha : a ∈ l) (H : ∀ b ∈ l, b ≠ a → h b = []) (hx : h a = x) :
    l.flatMap h = x := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons]
    rcases List.nodup_cons.mp hn with ⟨hb, hn'⟩
    by_cases hba : b = a
    · subst hba
      rw [hx, fm_nil l h (fun c hc => H c (List.mem_cons_of_mem _ hc) (fun e => hb (e ▸ hc)))]
      simp
    · rw [H b (by simp) hba, List.nil_append]
      exact ih hn' (by simpa [Ne.symm hba] using ha) (fun c hc hca => H c (List.mem_cons_of_mem _ hc) hca)

theorem bF_nil (c : ℕ → Bool) (v : ℕ) (g : Gadget) (H : ∀ rv ∈ g.outs, rv.2 ≠ v) : bF c v g = [] := by
  unfold bF
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro rv hrv
    simpa using H rv hrv

theorem fam_nil (c : ℕ → Bool) (v s : ℕ) (l : List Gadget) (H : ∀ g ∈ l, ∀ rv ∈ g.outs, rv.2 ≠ v) :
    (withScale s l).flatMap (bF c v) = [] := by
  unfold withScale
  apply fm_nil
  intro g hg
  rw [List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact bF_nil c v _ (H g0 hg0)

theorem dissNet_bias (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    (dissNet D).biasNbr c v =
      (withScale (b8 D) (gad8 D)).flatMap (bF c v) ++ (withScale (b9 D) [gad9 D 0, gad9 D 1]).flatMap (bF c v) ++
      (withScale (b10 D) [gad10 D]).flatMap (bF c v) ++ (withScale (b12 D) (gad12 D)).flatMap (bF c v) ++
      (withScale (b13 D) (gad13 D)).flatMap (bF c v) ++ (withScale (b14 D) (gad14 D)).flatMap (bF c v) ++
      (withScale b15 (gad15 D)).flatMap (bF c v) := by
  rw [biasNbr_eq]
  simp only [dissNet, List.flatMap_append]

theorem vg_inj (D : NorCkt) (κ κ' i i' t t' : ℕ) (hκ : κ < 2) (hκ' : κ' < 2) (hi : 1 ≤ i) (hi' : 1 ≤ i')
    (hiN : i ≤ D.N) (hiN' : i' ≤ D.N) (ht : t ≤ 28) (ht' : t' ≤ 28) (h : vg D κ i t = vg D κ' i' t') :
    κ = κ' ∧ i = i' ∧ t = t' := by
  unfold vg base blkSize at h
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
    simp at h <;> omega


def cf (v : ℕ) (e : ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  if e.1 = v then some (e.2.1, e.2.2) else if e.2.1 = v then some (e.1, e.2.2) else none

theorem cf_none (v : ℕ) (e : ℕ × ℕ × ℕ) (h1 : e.1 ≠ v) (h2 : e.2.1 ≠ v) : cf v e = none := by
  simp [cf, h1, h2]

theorem cf_snd (v : ℕ) (e : ℕ × ℕ × ℕ) (h1 : e.1 ≠ v) (h2 : e.2.1 = v) : cf v e = some (e.1, e.2.2) := by
  simp [cf, h1, h2]

theorem cf_fst (v : ℕ) (e : ℕ × ℕ × ℕ) (h1 : e.1 = v) : cf v e = some (e.2.1, e.2.2) := by
  simp [cf, h1]

theorem coreNbr_eq (H : BNet) (v : ℕ) : H.coreNbr v = H.E.filterMap (cf v) := rfl

theorem cf_nil (v : ℕ) (l : List (ℕ × ℕ × ℕ)) (h : ∀ e ∈ l, e.1 ≠ v ∧ e.2.1 ≠ v) :
    l.filterMap (cf v) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  simp [cf, h1, h2]

theorem mem_scaleE {s : ℕ} {l : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ} (h : e ∈ scaleE s l) :
    ∃ e0 ∈ l, e.1 = e0.1 ∧ e.2.1 = e0.2.1 := by
  unfold scaleE at h
  rw [List.mem_map] at h
  obtain ⟨e0, h0, rfl⟩ := h
  exact ⟨e0, h0, rfl, rfl⟩

def Reg (D : NorCkt) (u : ℕ) : Prop :=
  u ≤ 3 ∨ (6 ≤ u ∧ u < 6 + D.n + 29 * D.N + 4 * D.m + 4 * D.N + 4) ∨
    (6 + blkSize D ≤ u ∧ u < 6 + blkSize D + D.n + 29 * D.N + 4 * D.m + 4 * D.N + 4)

theorem Reg_small (D : NorCkt) (u : ℕ) (h : u ≤ 3) : Reg D u := Or.inl h

theorem Reg_vg (D : NorCkt) (κ i t : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (ht : t ≤ 28) :
    Reg D (vg D κ i t) := by
  unfold Reg vg base
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem Reg_vx (D : NorCkt) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    Reg D (vx D κ k) := by
  unfold Reg vx base
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem Reg_vu (D : NorCkt) (κ i j : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) (hj : 13 ≤ j) (hj' : j ≤ 16) :
    Reg D (vu D κ i j) := by
  unfold Reg vu base
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem Reg_vy (D : NorCkt) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) : Reg D (vy D κ j) := by
  unfold Reg vy base
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem Reg_vz (D : NorCkt) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) : Reg D (vz D κ j) := by
  unfold Reg vz base
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem inp_range (D : NorCkt) (hW : D.WF) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (1 ≤ (D.inp i).1 ∧ (D.inp i).1 ≤ D.N + D.n) ∧ (1 ≤ (D.inp i).2 ∧ (D.inp i).2 ≤ D.N + D.n) := by
  obtain ⟨h0, h1, h2⟩ := hW
  by_cases hc : i ≤ D.N - D.n
  · have := h1 i hi hc
    omega
  · have := h2 (i - (D.N - D.n)) (by omega) (by omega)
    rw [show D.N - D.n + (i - (D.N - D.n)) = i by omega] at this
    rw [this]
    omega

theorem Reg_vref (D : NorCkt) (κ r : ℕ) (hκ : κ < 2) (hr : 1 ≤ r) (hr' : r ≤ D.N + D.n) :
    Reg D (vref D κ r) := by
  unfold vref
  split_ifs with h
  · exact Reg_vg D κ r 0 hκ hr h (by norm_num)
  · exact Reg_vx D κ (r - D.N) hκ (by omega) (by omega)


theorem e34_reg (D : NorCkt) (hW : D.WF) : ∀ e ∈ e34 D, Reg D e.1 ∧ Reg D e.2.1 := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  intro e he
  simp only [e34, List.mem_flatMap, List.mem_append] at he
  obtain ⟨κ, hκ, he⟩ := he
  have hκ2 : κ < 2 := by simp at hκ; omega
  rcases he with he | ⟨t, ht, he⟩
  · simp only [e4b, List.mem_cons, List.mem_nil_iff, or_false] at he
    have h1 := Reg_vy D κ 1 hκ2 (by omega)
    have h0 := Reg_vy D κ 0 hκ2 (by omega)
    have hz1 := Reg_vz D κ 1 hκ2 (by omega)
    have hz0 := Reg_vz D κ 0 hκ2 (by omega)
    have htop := Reg_vy D κ (2 * D.N + 1) hκ2 le_rfl
    have hd : Reg D (vd κ) := Reg_small D _ (by unfold vd; omega)
    have hd' : Reg D (vd (1 - κ)) := Reg_small D _ (by unfold vd; omega)
    have r0 : Reg D 0 := Reg_small D _ (by norm_num)
    have r1 : Reg D 1 := Reg_small D _ (by norm_num)
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by assumption, by assumption⟩
  · rw [List.mem_range] at ht
    have hi : 1 ≤ t + 1 := by omega
    have hiN : t + 1 ≤ D.N := by omega
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inp_range D hW (t + 1) hi hiN
    have r0 : Reg D 0 := Reg_small D _ (by norm_num)
    have r1 : Reg D 1 := Reg_small D _ (by norm_num)
    have I1 := Reg_vref D κ (D.inp (t + 1)).1 hκ2 a1 a2
    have I2 := Reg_vref D κ (D.inp (t + 1)).2 hκ2 b1 b2
    rcases he with he | he
    · simp only [e3, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he0
      rcases he0 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h <;> subst h <;>
        exact ⟨by first | assumption | exact Reg_vg D _ _ _ hκ2 hi hiN (by norm_num),
               by first | assumption | exact Reg_vg D _ _ _ hκ2 hi hiN (by norm_num)⟩
    · simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        exact ⟨by first | assumption | exact Reg_vg D _ _ _ hκ2 hi hiN (by norm_num) |
                 exact Reg_vy D _ _ hκ2 (by omega) | exact Reg_vz D _ _ hκ2 (by omega),
               by first | assumption | exact Reg_vg D _ _ _ hκ2 hi hiN (by norm_num) |
                 exact Reg_vy D _ _ hκ2 (by omega) | exact Reg_vz D _ _ hκ2 (by omega)⟩

theorem e5_reg (D : NorCkt) (hW : D.WF) : ∀ e ∈ e5 D, Reg D e.1 ∧ Reg D e.2.1 := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  intro e he
  have r0 : Reg D 0 := Reg_small D _ (by norm_num)
  have r1 : Reg D 1 := Reg_small D _ (by norm_num)
  have d0 : Reg D (vd 0) := Reg_small D _ (by unfold vd; omega)
  have d1 : Reg D (vd 1) := Reg_small D _ (by unfold vd; omega)
  simp only [e5, List.mem_append, List.mem_flatMap] at he
  rcases he with he | ⟨κ, hκ, t, ht, he⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · have hκ2 : κ < 2 := by simp at hκ; omega
    rw [List.mem_range] at ht
    have hd : Reg D (vd κ) := Reg_small D _ (by unfold vd; omega)
    have hd' : Reg D (vd (1 - κ)) := Reg_small D _ (by unfold vd; omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with h | h | h | h | h | h | h | h <;> subst h <;>
      exact ⟨by first | assumption | exact Reg_vg D _ _ _ hκ2 (by omega) (by omega) (by norm_num) |
               exact Reg_vu D _ _ _ hκ2 (by omega) (by omega) (by norm_num) (by norm_num),
             by first | assumption | exact Reg_vg D _ _ _ hκ2 (by omega) (by omega) (by norm_num) |
               exact Reg_vu D _ _ _ hκ2 (by omega) (by omega) (by norm_num) (by norm_num)⟩

theorem e2_small : ∀ e ∈ e2, e.1 < 6 ∧ e.2.1 < 6 := by
  intro e he
  simp only [e2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [vd, vU]

theorem not_Reg_v7 (D : NorCkt) (κ k t : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) (ht : t ≤ 4) :
    ¬ Reg D (v7 D κ k t) := by
  unfold Reg v7 base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem fm_scaleE (v s : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    (scaleE s l).filterMap (cf v) = (l.filterMap (cf v)).map (fun p => (p.1, s * p.2)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [scaleE, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    unfold cf
    split_ifs <;> simp

theorem coreNbr_S7 (D : NorCkt) (hW : D.WF) (v : ℕ) (hv : ¬ Reg D v) (hv6 : 6 ≤ v) :
    (dissNet D).coreNbr v =
      ((e6 D).filterMap (cf v)).map (fun p => (p.1, s6 D * p.2)) ++
        ((e7 D).filterMap (cf v)).map (fun p => (p.1, s7 D * p.2)) := by
  have hn : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, Reg D e.1 ∧ Reg D e.2.1) → ∀ s,
      (scaleE s l).filterMap (cf v) = [] := by
    intro l hl s
    apply cf_nil
    intro e he
    obtain ⟨e0, he0, h1, h2⟩ := mem_scaleE he
    rw [h1, h2]
    exact ⟨fun h => hv (h ▸ (hl e0 he0).1), fun h => hv (h ▸ (hl e0 he0).2)⟩
  have h2 : (scaleE (s2 D) e2).filterMap (cf v) = [] := by
    apply cf_nil
    intro e he
    obtain ⟨e0, he0, h1, h2⟩ := mem_scaleE he
    rw [h1, h2]
    have := e2_small e0 he0
    constructor <;> intro h <;> apply hv <;> unfold Reg <;> omega
  rw [coreNbr_eq]
  simp only [dissNet, List.filterMap_append]
  rw [h2, hn _ (e34_reg D hW), hn _ (e5_reg D hW), fm_scaleE, fm_scaleE]
  simp


theorem e6_lam (D : NorCkt) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (e6 D).filterMap (cf (v7 D κ k 4)) = [] := by
  apply cf_nil
  intro e he
  simp only [e6, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false, List.mem_range] at he
  obtain ⟨κ', hκ', t, ht, he⟩ := he
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;>
    rcases he with rfl | rfl <;> simp only [vd, v7, base, blkSize] <;> omega

set_option maxHeartbeats 4000000 in
theorem e7_lam (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (e7 D).filterMap (cf (v7 D κ k 4)) = [(v7 D (1 - κ) k 3, 1)] := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold e7
  rw [List.filterMap_flatMap]
  apply fm_single _ _ (1 - κ) _ (by simp) (by simp; omega)
  · intro κ' hκ' hne
    rw [List.filterMap_flatMap]
    apply fm_nil
    intro t ht
    rw [List.mem_range] at ht
    apply cf_nil
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκ'
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;> simp at hne <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vd, v7, vg, base, blkSize] <;> omega
  · rw [List.filterMap_flatMap]
    apply fm_single _ _ (k - 1) _ (List.nodup_range) (by simp; omega)
    · intro t ht hne
      rw [List.mem_range] at ht
      apply cf_nil
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [vd, v7, vg, base, blkSize] <;> omega
    · rw [show k - 1 + 1 = k by omega, show 1 - (1 - κ) = κ by omega]
      dsimp only
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
      · iterate 11 (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vd, v7, vg, base, blkSize] <;> omega))
        rw [List.filterMap_cons_some, List.filterMap_nil]
        apply cf_snd <;> simp only [vd, v7, vg, base, blkSize] <;> omega

theorem e67_noU (D : NorCkt) : ∀ e ∈ e6 D ++ e7 D, (e.1 < 4 ∨ 6 ≤ e.1) ∧ (e.2.1 < 4 ∨ 6 ≤ e.2.1) := by
  intro e he
  simp only [List.mem_append, e6, e7, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with ⟨κ, hκ, t, -, he⟩ | ⟨κ, hκ, t, -, he⟩
  · rcases hκ with rfl | rfl <;> rcases he with rfl | rfl <;> simp only [vd, v7, base] <;> omega
  · rcases hκ with rfl | rfl <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vd, v7, vg, base] <;> omega

theorem coreNbr_U (D : NorCkt) (hW : D.WF) (κ : ℕ) (hκ : κ < 2) :
    (dissNet D).coreNbr (vU κ) = ((e2.filterMap (cf (vU κ))).map (fun p => (p.1, s2 D * p.2))) := by
  have hn : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, (e.1 < 4 ∨ 6 ≤ e.1) ∧ (e.2.1 < 4 ∨ 6 ≤ e.2.1)) → ∀ s,
      (scaleE s l).filterMap (cf (vU κ)) = [] := by
    intro l hl s
    apply cf_nil
    intro e he
    obtain ⟨e0, he0, h1, h2⟩ := mem_scaleE he
    rw [h1, h2]
    have := hl e0 he0
    unfold vU
    omega
  have hR : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, Reg D e.1 ∧ Reg D e.2.1) →
      ∀ e ∈ l, (e.1 < 4 ∨ 6 ≤ e.1) ∧ (e.2.1 < 4 ∨ 6 ≤ e.2.1) := by
    intro l hl e he
    have := hl e he
    unfold Reg at this
    omega
  rw [coreNbr_eq]
  simp only [dissNet, List.filterMap_append]
  rw [hn _ (hR _ (e34_reg D hW)), hn _ (hR _ (e5_reg D hW)),
    hn _ (fun e he => e67_noU D e (List.mem_append_left _ he)),
    hn _ (fun e he => e67_noU D e (List.mem_append_right _ he)), fm_scaleE]
  simp


def blk7 (D : NorCkt) (κ k : ℕ) : List (ℕ × ℕ × ℕ) :=
  let w := 4 ^ k
  let a := v7 D κ k
  let w1 := vg D κ (2 * D.m + k) 0
  let w2 := vg D κ (2 * D.m + D.n + k) 0
  [(vd κ, a 1, w), (vd κ, 1, w), (1, a 1, w), (a 1, w1, 1), (a 1, a 3, 2), (w1, a 3, 1),
   (w2, a 3, 1), (a 2, w2, 1), (a 2, a 3, 2), (a 2, a 0, 2), (a 2, 0, 2),
   (a 3, v7 D (1 - κ) k 4, 1)]

set_option maxHeartbeats 4000000 in
theorem e7_own (D : NorCkt) (hW : D.WF) (κ k s : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) (hs : s ≤ 3) :
    (e7 D).filterMap (cf (v7 D κ k s)) = (blk7 D κ k).filterMap (cf (v7 D κ k s)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold e7
  rw [List.filterMap_flatMap]
  apply fm_single _ _ κ _ (by simp) (by simp; omega)
  · intro κ' hκ' hne
    rw [List.filterMap_flatMap]
    apply fm_nil
    intro t ht
    rw [List.mem_range] at ht
    apply cf_nil
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκ'
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;> simp at hne <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vd, v7, vg, base, blkSize] <;> omega
  · rw [List.filterMap_flatMap]
    apply fm_single _ _ (k - 1) _ (List.nodup_range) (by simp; omega)
    · intro t ht hne
      rw [List.mem_range] at ht
      apply cf_nil
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [vd, v7, vg, base, blkSize] <;> omega
    · rw [show k - 1 + 1 = k by omega]
      rfl

theorem e6_nil (D : NorCkt) (κ k s : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) (hs : 1 ≤ s) (hs' : s ≤ 4) :
    (e6 D).filterMap (cf (v7 D κ k s)) = [] := by
  apply cf_nil
  intro e he
  simp only [e6, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false, List.mem_range] at he
  obtain ⟨κ', hκ', t, ht, he⟩ := he
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;>
    rcases he with rfl | rfl <;> simp only [vd, v7, base, blkSize] <;> omega

theorem e6_dhat (D : NorCkt) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (e6 D).filterMap (cf (v7 D κ k 0)) = [(vd κ, 4 ^ k)] := by
  unfold e6
  rw [List.filterMap_flatMap]
  apply fm_single _ _ κ _ (by simp) (by simp; omega)
  · intro κ' hκ' hne
    rw [List.filterMap_flatMap]
    apply fm_nil
    intro t ht
    rw [List.mem_range] at ht
    apply cf_nil
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he hκ'
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;> simp at hne <;>
      rcases he with rfl | rfl <;> simp only [vd, v7, base, blkSize] <;> omega
  · rw [List.filterMap_flatMap]
    apply fm_single _ _ (k - 1) _ (List.nodup_range) (by simp; omega)
    · intro t ht hne
      rw [List.mem_range] at ht
      apply cf_nil
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
        rcases he with rfl | rfl <;> simp only [vd, v7, base, blkSize] <;> omega
    · rw [show k - 1 + 1 = k by omega]
      rw [List.filterMap_cons_none (cf_none _ _ (by simp only [v7, base]; omega) (by simp only [vd, v7, base]; omega)),
        List.filterMap_cons_some (cf_fst (v7 D κ k 0) (v7 D κ k 0, vd κ, 4 ^ k) rfl), List.filterMap_nil]

set_option maxHeartbeats 4000000 in
theorem blk7_s0 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (blk7 D κ k).filterMap (cf (v7 D κ k 0)) = [(v7 D κ k 2, 2)] := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold blk7
  dsimp only
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
  · repeat (first
      | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vd, v7, vg, base, blkSize] <;> omega))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vd, v7, vg, base, blkSize]; omega)))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vd, v7, vg, base, blkSize] <;> omega)))
    rw [List.filterMap_nil]

set_option maxHeartbeats 4000000 in
theorem blk7_s1 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (blk7 D κ k).filterMap (cf (v7 D κ k 1)) = [(vd κ, 4 ^ k), (1, 4 ^ k), (vg D κ (2 * D.m + k) 0, 1), (v7 D κ k 3, 2)] := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold blk7
  dsimp only
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
  · repeat (first
      | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vd, v7, vg, base, blkSize] <;> omega))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vd, v7, vg, base, blkSize]; omega)))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vd, v7, vg, base, blkSize] <;> omega)))
    rw [List.filterMap_nil]

set_option maxHeartbeats 4000000 in
theorem blk7_s2 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (blk7 D κ k).filterMap (cf (v7 D κ k 2)) = [(vg D κ (2 * D.m + D.n + k) 0, 1), (v7 D κ k 3, 2), (v7 D κ k 0, 2), (0, 2)] := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold blk7
  dsimp only
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
  · repeat (first
      | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vd, v7, vg, base, blkSize] <;> omega))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vd, v7, vg, base, blkSize]; omega)))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vd, v7, vg, base, blkSize] <;> omega)))
    rw [List.filterMap_nil]

set_option maxHeartbeats 4000000 in
theorem blk7_s3 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (blk7 D κ k).filterMap (cf (v7 D κ k 3)) = [(v7 D κ k 1, 2), (vg D κ (2 * D.m + k) 0, 1), (vg D κ (2 * D.m + D.n + k) 0, 1), (v7 D κ k 2, 2), (v7 D (1 - κ) k 4, 1)] := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  unfold blk7
  dsimp only
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
  · repeat (first
      | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vd, v7, vg, base, blkSize] <;> omega))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vd, v7, vg, base, blkSize]; omega)))
      | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vd, v7, vg, base, blkSize] <;> omega)))
    rw [List.filterMap_nil]

def NYZ (D : NorCkt) (u : ℕ) : Prop :=
  u < 6 ∨ (6 ≤ u ∧ u < 6 + D.n + 29 * D.N + 4 * D.m) ∨
    (6 + D.n + 29 * D.N + 4 * D.m + 4 * D.N + 4 ≤ u ∧ u < 6 + blkSize D + D.n + 29 * D.N + 4 * D.m) ∨
    (6 + blkSize D + D.n + 29 * D.N + 4 * D.m + 4 * D.N + 4 ≤ u)

theorem range_fm_window {β : Type} (N a w : ℕ) (h : ℕ → List β) (haw : a + w ≤ N)
    (H : ∀ t < N, (t < a ∨ a + w ≤ t) → h t = []) :
    (List.range N).flatMap h = (List.range' a w).flatMap h := by
  have e : List.range N = List.range' 0 a ++ List.range' a w ++ List.range' (a + w) (N - a - w) := by
    rw [List.range_eq_range', List.append_assoc, List.range'_append_1]
    have := @List.range'_append_1 0 a (w + (N - a - w))
    rw [Nat.zero_add] at this
    rw [this]
    congr 1; omega
  rw [e, List.flatMap_append, List.flatMap_append, fm_nil (List.range' 0 a), fm_nil (List.range' (a + w) _)]
  · simp
  · intro t ht
    rw [List.mem_range'] at ht
    exact H t (by omega) (by omega)
  · intro t ht
    rw [List.mem_range'] at ht
    exact H t (by omega) (by omega)

theorem e3_nyz (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    ∀ e ∈ e3 D κ i, NYZ D e.1 ∧ NYZ D e.2.1 := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inp_range D hW i hi hiN
  have I1 : NYZ D (vref D κ (D.inp i).1) := by
    unfold vref; split_ifs <;> unfold NYZ <;> simp only [vg, vx, base, blkSize] <;>
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega
  have I2 : NYZ D (vref D κ (D.inp i).2) := by
    unfold vref; split_ifs <;> unfold NYZ <;> simp only [vg, vx, base, blkSize] <;>
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega
  have G : ∀ t ≤ 28, NYZ D (vg D κ i t) := by
    intro t ht; unfold NYZ; simp only [vg, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega
  have r0 : NYZ D 0 := Or.inl (by norm_num)
  have r1 : NYZ D 1 := Or.inl (by norm_num)
  intro e he
  simp only [e3, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he0
  rcases he0 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst h <;>
    exact ⟨by first | assumption | exact G _ (by norm_num), by first | assumption | exact G _ (by norm_num)⟩

theorem e5_nyz (D : NorCkt) (hW : D.WF) : ∀ e ∈ e5 D, NYZ D e.1 ∧ NYZ D e.2.1 := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  intro e he
  simp only [e5, List.mem_append, List.mem_flatMap] at he
  rcases he with he | ⟨κ, hκ, t, ht, he⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [NYZ, vd]
  · rw [List.mem_range] at ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he hκ
    rcases hκ with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [NYZ, vg, vu, vd, base, blkSize] <;> omega

theorem e67_nyz (D : NorCkt) (hW : D.WF) : ∀ e ∈ e6 D ++ e7 D, NYZ D e.1 ∧ NYZ D e.2.1 := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  intro e he
  simp only [List.mem_append, e6, e7, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_range] at he
  rcases he with ⟨κ, hκ, t, ht, he⟩ | ⟨κ, hκ, t, ht, he⟩
  · rcases hκ with rfl | rfl <;> rcases he with rfl | rfl <;> simp only [NYZ, vd, v7, base, blkSize] <;> omega
  · rcases hκ with rfl | rfl <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [NYZ, vd, v7, vg, base, blkSize] <;> omega

def inYZ (D : NorCkt) (κ v : ℕ) : Prop :=
  base D κ + D.n + 29 * D.N + 4 * D.m ≤ v ∧ v < base D κ + D.n + 29 * D.N + 4 * D.m + 4 * D.N + 4

set_option maxHeartbeats 4000000 in
theorem coreNbr_YZ (D : NorCkt) (hW : D.WF) (κ v : ℕ) (hκ : κ < 2) (hv : inYZ D κ v) :
    (dissNet D).coreNbr v = ((e4b D κ).filterMap (cf v) ++
      (List.range D.N).flatMap (fun t => (e4 D κ (t + 1)).filterMap (cf v))).map (fun p => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  have hnv : ¬ NYZ D v := by
    unfold inYZ base at hv; unfold NYZ
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp at hv <;> omega
  have hn : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, NYZ D e.1 ∧ NYZ D e.2.1) → ∀ s,
      (scaleE s l).filterMap (cf v) = [] := by
    intro l hl s
    apply cf_nil
    intro e he
    obtain ⟨e0, he0, h1, h2⟩ := mem_scaleE he
    rw [h1, h2]
    exact ⟨fun h => hnv (h ▸ (hl e0 he0).1), fun h => hnv (h ▸ (hl e0 he0).2)⟩
  have h2 : ∀ e ∈ e2, NYZ D e.1 ∧ NYZ D e.2.1 := by
    intro e he; have := e2_small e he; exact ⟨Or.inl this.1, Or.inl this.2⟩
  rw [coreNbr_eq]
  simp only [dissNet, List.filterMap_append]
  rw [hn _ h2, hn _ (e5_nyz D hW), hn _ (fun e he => e67_nyz D hW e (List.mem_append_left _ he)),
    hn _ (fun e he => e67_nyz D hW e (List.mem_append_right _ he)), fm_scaleE]
  simp only [List.nil_append, List.append_nil]
  congr 1
  unfold e34
  rw [List.filterMap_flatMap]
  apply fm_single _ _ κ _ (by simp) (by simp; omega)
  · intro κ' hκ' hne
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκ'
    apply cf_nil
    intro e he
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at he
    have hκ'2 : κ' < 2 := by omega
    rcases he with he | ⟨t, ht, he | he⟩
    · simp only [e4b, List.mem_cons, List.mem_nil_iff, or_false] at he
      unfold inYZ base at hv
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;> simp at hne <;>
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [vy, vz, vd, base, blkSize] at hv ⊢ <;> omega
    · have := e3_nyz D hW κ' (t + 1) hκ'2 (by omega) (by omega) e he
      exact ⟨fun h => hnv (h ▸ this.1), fun h => hnv (h ▸ this.2)⟩
    · simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
      unfold inYZ base at hv
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases hκ' with rfl | rfl <;> simp at hne <;>
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [vy, vz, vg, base, blkSize] at hv ⊢ <;> omega
  · rw [List.filterMap_append, List.filterMap_flatMap]
    congr 1
    apply List.flatMap_congr
    intro t ht
    rw [List.mem_range] at ht
    rw [List.filterMap_append, cf_nil _ _ (fun e he => by
      have := e3_nyz D hW κ (t + 1) hκ (by omega) (by omega) e he
      exact ⟨fun h => hnv (h ▸ this.1), fun h => hnv (h ▸ this.2)⟩), List.nil_append]

end K1C


