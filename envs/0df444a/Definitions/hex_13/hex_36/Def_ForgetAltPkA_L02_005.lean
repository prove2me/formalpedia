-- Prove2me | Definitions.hex_13.hex_36.Def_ForgetAltPkA_L02_005
-- name    : ForgetAltPkA_L02_005
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:56:17.845135+00:00
-- url     : https://prove2.me/theorems/1336f2ee-fa13-56aa-b2ea-01b8e30181d9
-- title:
--   Forgetting Alternation packaged proof, part 02_005
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L02_005` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Mathlib
import Theorems.hex_5a.hex_1e.Thm_ForgetAlt_lemma_3_8
import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
import Definitions.hex_2c.hex_e8.Def_ForgetAltPkA_L01_004
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} {mp : ℕ}
variable {s : St V}
theorem edgeOK_symm {s : St V} {a b : ExtV V} (h : EdgeOK G M s a b) : EdgeOK G M s b a :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
theorem ord_cases (s : St V) (x0 y0 : ExtV V) :
    ord s x0 y0 = (x0, y0) ∨ ord s x0 y0 = (y0, x0) := by
  classical
  unfold ord; split_ifs
  · right; rfl
  · left; rfl
theorem walk_ord (hI : Inv G M s) {x0 y0 : ExtV V} {w : ℕ} (hw : s.walk = some (x0, y0, w))
    (hne : x0 ≠ y0) :
    w = s.cur ∧ ∃ a b, EdgeOK G M s a b ∧ vlevelE G M s(a, b) = w ∧
      ord s x0 y0 = (s.top a, s.top b) ∧ ¬ s.A (s.top a) < s.A (s.top b) ∧
      s.top a ≠ s.top b := by
  classical
  obtain ⟨hwc, a, b, hab, hv, rfl, rfl⟩ := hI.walk _ _ _ hw
  refine ⟨hwc, ?_⟩
  unfold ord
  split_ifs with h
  · exact ⟨b, a, edgeOK_symm hab, by rw [vlevelE_symm]; exact hv, rfl, not_lt.2 h.le,
      fun h' => hne h'.symm⟩
  · exact ⟨a, b, hab, hv, rfl, h, hne⟩
theorem walk_good (hM : M.IsMatching) (hI : Inv G M s) {x0 y0 : ExtV V} {w : ℕ}
    (hw : s.walk = some (x0, y0, w)) (hne : x0 ≠ y0) :
    let x := (ord s x0 y0).1
    s.A x ≠ ⊤ ∧ ¬ Decided s x ∧ vlevelV G M x = w ∧ s.top x = x ∧ x ≠ .f ∧
      s.top (s.par x) ≠ x ∧ ¬ bad s x w := by
  intro x
  obtain ⟨hwc, a, b, hab, hv, hord, hle, htne⟩ := walk_ord hI hw hne
  have hx : x = s.top a := by simp only [x, hord]
  have hxA : s.A x ≠ ⊤ := by rw [hx]; exact top_A hI hab.2.1
  have hxd : ¬ Decided s x := by rw [hx]; exact hI.topT a
  have hsep := sep hI hab.2.1 hab.2.2.1 htne hle
  rw [← hx] at hsep
  have hanc : ∃ k, (parT s.par)^[k] a = x := by rw [hx]; exact top_anc hI a
  have hinc := incoming_of_sep hI hab hanc hsep
  have h38 := (lemma_3_8 G M hM _ (ext_ABT hI)).1 x (reach_of_A hI hxA)
  have hle1 : vlevelV G M x ≤ w := by
    rw [h38, ← hv]; exact iInf₂_le _ hinc
  have hge1 : ¬ vlevelV G M x < w := by
    rw [hwc]; exact fun h => hxd (hI.compB x h)
  have hvx : vlevelV G M x = w := le_antisymm hle1 (not_lt.1 hge1)
  have hxf : x ≠ .f := by
    rintro hf
    rw [hf, vlevelV_def, distB_f] at hvx
    simp at hvx
  have htx : s.top x = x := hI.topU x hxd
  have hpx : s.top (s.par x) ≠ x := by
    intro h
    have hpA := hI.parD x hxA
    have h1 := top_le hI hpA
    have h2 := parT_lt hI hxA hxf
    rw [parT_of_ne' _ hxf] at h2
    rw [h] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  refine ⟨hxA, hxd, hvx, htx, hxf, hpx, ?_⟩
  rintro (h | h | h | h)
  · exact hxA h
  · exact hxd h
  · exact hpx h
  · rw [hI.aeq x hxA] at h
    have : distA G M x ≤ vlevelV G M x := by rw [vlevelV_def]; exact le_self_add
    rw [hvx] at this
    exact absurd h (not_lt.2 this)
theorem inv_edge (hI : Inv G M s) (hw : s.walk = none) {y z : ExtV V}
    (hq : (s.cur, Ent.edge y z) ∈ s.Q) :
    Inv G M { s with Q := s.Q.erase (s.cur, Ent.edge y z),
                     walk := some (s.top y, s.top z, s.cur) } := by
  have hne : ∀ v' p' k' b, (b, Ent.disc v' p' k') ≠ (s.cur, Ent.edge y z) := by
    intro v' p' k' b he; simp at he
  refine
    { snd := hI.snd
      aeq := hI.aeq
      dalpha := hI.dalpha
      undisc := hI.undisc
      parC := hI.parC
      parD := hI.parD
      parf := hI.parf
      compA := hI.compA
      compB := hI.compB
      topD := hI.topD
      topU := hI.topU
      topT := hI.topT
      qd := fun b v' p' k' h => hI.qd b v' p' k' (Multiset.mem_of_mem_erase h)
      qdc := ?_
      qdf := ?_
      qe := fun b y z h => hI.qe b y z (Multiset.mem_of_mem_erase h)
      ins := hI.ins
      proc := ?_
      walk := ?_ }
  · intro v' p' j hA' hadj hD
    show _ ∈ s.Q.erase _
    rw [Multiset.mem_erase_of_ne (hne _ _ _ _)]
    exact hI.qdc v' p' j hA' hadj hD
  · intro h
    show _ ∈ s.Q.erase _
    rw [Multiset.mem_erase_of_ne (hne _ _ _ _)]
    exact hI.qdf h
  · intro y' z' h
    show (∃ b, _ ∈ s.Q.erase _ ∨ _ ∈ s.Q.erase _) ∨ _
    rcases hI.proc y' z' h with ⟨b, hb⟩ | ⟨w, hw' | hw'⟩ | h
    · rcases hb with hb | hb
      · by_cases he : (b, Ent.edge y' z') = (s.cur, Ent.edge y z)
        · simp only [Prod.mk.injEq, Ent.edge.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          right; left; exact ⟨s.cur, Or.inl rfl⟩
        · left; exact ⟨b, Or.inl ((Multiset.mem_erase_of_ne he).2 hb)⟩
      · by_cases he : (b, Ent.edge z' y') = (s.cur, Ent.edge y z)
        · simp only [Prod.mk.injEq, Ent.edge.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          right; left; exact ⟨s.cur, Or.inr rfl⟩
        · left; exact ⟨b, Or.inr ((Multiset.mem_erase_of_ne he).2 hb)⟩
    · rw [hw] at hw'; cases hw'
    · rw [hw] at hw'; cases hw'
    · right; right; exact h
  · intro x0 y0 w h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hok, hv⟩ := hI.qe _ _ _ hq
    exact ⟨rfl, y, z, hok, hv, rfl, rfl⟩
theorem inv_walkEnd (hI : Inv G M s) {x : ExtV V} {w : ℕ} (hw : s.walk = some (x, x, w)) :
    Inv G M { s with walk := none } := by
  refine
    { snd := hI.snd
      aeq := hI.aeq
      dalpha := hI.dalpha
      undisc := hI.undisc
      parC := hI.parC
      parD := hI.parD
      parf := hI.parf
      compA := hI.compA
      compB := hI.compB
      topD := hI.topD
      topU := hI.topU
      topT := hI.topT
      qd := hI.qd
      qdc := hI.qdc
      qdf := hI.qdf
      qe := hI.qe
      ins := hI.ins
      proc := ?_
      walk := fun x0 y0 w h => by cases h }
  intro y z h
  rcases hI.proc y z h with h | ⟨w', hw' | hw'⟩ | h
  · left; exact h
  · rw [hw] at hw'
    simp only [Option.some.injEq, Prod.mk.injEq] at hw'
    right; right; rw [← hw'.1, ← hw'.2.1]
  · rw [hw] at hw'
    simp only [Option.some.injEq, Prod.mk.injEq] at hw'
    right; right; rw [← hw'.1, ← hw'.2.1]
  · right; right; exact h
theorem not_bad (hM : M.IsMatching) (hI : Inv G M s) {x0 y0 : ExtV V} {w : ℕ}
    (hw : s.walk = some (x0, y0, w)) (hne : x0 ≠ y0) : ¬ bad s (ord s x0 y0).1 w :=
  (walk_good hM hI hw hne).2.2.2.2.2.2
section contract
variable {x y : ExtV V} {w : ℕ}
theorem C_A : (contract s x y w).A = s.A := rfl
theorem C_par : (contract s x y w).par = s.par := rfl
theorem C_Q : (contract s x y w).Q = s.Q := rfl
theorem C_ins : (contract s x y w).ins = s.ins := rfl
theorem C_cur : (contract s x y w).cur = s.cur := rfl
theorem C_walk : (contract s x y w).walk = some (s.top (s.par x), y, w) := rfl
theorem C_D (θ : Parity) (u : ExtV V) : (contract s x y w).D θ u =
    if θ = ubeta s x ∧ u = x then ((w - (s.A x).toNat : ℕ) : ℕ∞) else s.D θ u := rfl
theorem C_top (u : ExtV V) : (contract s x y w).top u =
    if s.top u = x then s.top (s.par x) else s.top u := rfl
theorem C_ubeta (u : ExtV V) : ubeta (contract s x y w) u = ubeta s u := rfl
theorem C_D_ne {θ : Parity} {u : ExtV V} (h : ¬ (θ = ubeta s x ∧ u = x)) :
    (contract s x y w).D θ u = s.D θ u := by
  rw [C_D, if_neg h]
theorem C_decided (hx : ¬ Decided s x) (u : ExtV V) :
    Decided (contract s x y w) u ↔ Decided s u ∨ u = x := by
  unfold Decided
  rw [C_ubeta]
  by_cases hu : u = x
  · subst hu
    rw [C_D, if_pos ⟨rfl, rfl⟩]
    simp
  · rw [C_D_ne (fun h => hu h.2)]
    simp [hu]
theorem C_D_old (hx : ¬ Decided s x) {θ : Parity} {u : ExtV V} (h : s.D θ u ≠ ⊤) :
    (contract s x y w).D θ u = s.D θ u := by
  apply C_D_ne
  rintro ⟨rfl, rfl⟩
  exact hx h
theorem C_top_of_ne {u : ExtV V} (h : s.top u ≠ x) : (contract s x y w).top u = s.top u := by
  rw [C_top, if_neg h]
theorem C_top_of_eq {u : ExtV V} (h : s.top u = x) :
    (contract s x y w).top u = s.top (s.par x) := by
  rw [C_top, if_pos h]
end contract
theorem walk_update (hI : Inv G M s) {x0 y0 : ExtV V} {w : ℕ}
    (hw : s.walk = some (x0, y0, w)) (hne : x0 ≠ y0) {u1 u2 : ExtV V}
    (h1 : x0 = s.top u1) (h2 : y0 = s.top u2) :
    let s2 := contract s (ord s x0 y0).1 (ord s x0 y0).2 w
    s2.walk = some (s2.top u1, s2.top u2, w) ∨ s2.walk = some (s2.top u2, s2.top u1, w) := by
  intro s2
  rcases ord_cases s x0 y0 with h | h
  · left
    simp only [s2, h, C_walk]
    rw [C_top_of_eq h1.symm, C_top_of_ne (by rw [← h2]; exact fun h => hne h.symm), ← h2]
  · right
    simp only [s2, h, C_walk]
    rw [C_top_of_eq h2.symm, C_top_of_ne (by rw [← h1]; exact hne), ← h1]
theorem inv_walkStep (hM : M.IsMatching) (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp)
    (hI : Inv G M s) {x0 y0 : ExtV V} {w : ℕ} (hw : s.walk = some (x0, y0, w))
    (hne : x0 ≠ y0) :
    Inv G M (notify G M mp (contract s (ord s x0 y0).1 (ord s x0 y0).2 w) (ord s x0 y0).1
      (ubeta s (ord s x0 y0).1)) := by
  obtain ⟨hxA, hxd, hvx, htx, hxf, hpx, -⟩ := walk_good hM hI hw hne
  obtain ⟨hwc, a, b, hab, hv, hord, hle, htne⟩ := walk_ord hI hw hne
  set x := (ord s x0 y0).1 with hxdef
  set y := (ord s x0 y0).2 with hydef
  have hxa : x = s.top a := by rw [hxdef, hord]
  have hyb : y = s.top b := by rw [hydef, hord]
  set s2 := contract s x y w with hs2
  have hub : ubeta s x = beta G M x := ubeta_eq hI hxA
  have hdA := hI.aeq x hxA
  have hBfin : distB G M x ≠ ⊤ := by
    intro h; rw [vlevelV_def, h] at hvx; simp at hvx
  obtain ⟨r, hr⟩ := exists_nat_of_ne_top hBfin
  obtain ⟨a0, ha0⟩ := exists_nat_of_ne_top (hdA ▸ hxA : distA G M x ≠ ⊤)
  have hw_eq : w = a0 + r := by
    rw [vlevelV_def, ha0, hr] at hvx; exact_mod_cast hvx.symm
  have hAx : (s.A x).toNat = a0 := by rw [hdA, ha0]; rfl
  have hwr : w - (s.A x).toNat = r := by rw [hAx]; omega
  have hab0 : a0 < r := by
    have := distA_lt_distB (reach_of_A hI hxA)
    rw [ha0, hr] at this; exact_mod_cast this
  have hDv : s2.D (ubeta s x) x = (r : ℕ∞) := by
    rw [hs2, C_D, if_pos ⟨rfl, rfl⟩, hwr]
  have hdec := C_decided (y := y) (w := w) hxd
  have hsnd : ∀ θ u, s2.D θ u ≠ ⊤ → s2.D θ u = dist G M θ u := by
    intro θ u h
    by_cases hc : θ = ubeta s x ∧ u = x
    · obtain ⟨rfl, rfl⟩ := hc
      rw [hDv, hub, dist_beta, hr]
    · rw [hs2, C_D_ne hc] at h ⊢; exact hI.snd θ u h
  refine inv_notify (s := s2) (v := x) (θ := ubeta s x) (r := r) hmp hsnd
    hI.aeq ?_ ?_ hI.parC hI.parD hI.parf hI.compA ?_ ?_ ?_ ?_ ?_ ?_ hI.qdf hI.qe ?_ ?_ ?_
    hxA hDv ?_ ?_
  · 
    intro u h
    rw [hs2, C_D_ne]
    · exact hI.dalpha u h
    · rintro ⟨h1, rfl⟩
      unfold ubeta at h1
      exact parity_ne_flip _ h1
  · 
    intro u θ h
    have hu : u ≠ x := by rintro rfl; exact hxA h
    rw [hs2, C_D_ne (fun h' => hu h'.2)]; exact hI.undisc u θ h
  · 
    intro u h; exact (hdec u).2 (Or.inl (hI.compB u h))
  · 
    intro u h
    rw [hs2, C_par]
    rcases (hdec u).1 h with h' | rfl
    · rw [C_top, C_top, hI.topD u h']
    · rw [C_top_of_eq htx, C_top_of_ne hpx]
  · 
    intro u h
    have h1 : ¬ Decided s u := fun h' => h ((hdec u).2 (Or.inl h'))
    have h2 : u ≠ x := fun h' => h ((hdec u).2 (Or.inr h'))
    rw [hs2, C_top_of_ne (by rw [hI.topU u h1]; exact h2), hI.topU u h1]
  · 
    intro u h
    rw [hs2, C_top] at h
    split_ifs at h with hc
    · rcases (hdec _).1 h with h' | h'
      · exact hI.topT _ h'
      · exact hpx h'
    · rcases (hdec _).1 h with h' | h'
      · exact hI.topT _ h'
      · exact hc h'
  · 
    intro b v' p k h
    obtain ⟨hb, hc⟩ := hI.qd b v' p k h
    refine ⟨hb, hc.imp id ?_⟩
    rintro ⟨j, hj, hadj, hD⟩
    exact ⟨j, hj, hadj, by rw [hs2, C_D_old hxd (by rw [hD]; exact ENat.natCast_ne_top j)]; exact hD⟩
  · 
    intro v' p j hA' hadj hD
    by_cases hc : p = x ∧ rho G M s(p, v') = ubeta s x
    · left; exact hc
    · right
      rw [hs2, C_D_ne (fun h => hc ⟨h.2, h.1⟩)] at hD
      exact hI.qdc v' p j hA' hadj hD
  · 
    intro y' z' hadj hy hz hDy hDz h1 h2
    by_cases hc1 : y' = x ∧ rho G M s(y', z') = ubeta s x
    · right; left; exact hc1
    by_cases hc2 : z' = x ∧ rho G M s(y', z') = ubeta s x
    · right; right; exact hc2
    left
    rw [hs2, C_D_ne (fun h => hc1 ⟨h.2, h.1⟩)] at hDy
    rw [hs2, C_D_ne (fun h => hc2 ⟨h.2, h.1⟩)] at hDz
    exact hI.ins y' z' hadj hy hz hDy hDz h1 h2
  · 
    intro y' z' h
    rcases hI.proc y' z' h with h | ⟨w', hw' | hw'⟩ | h
    · left; exact h
    · rw [hw] at hw'
      simp only [Option.some.injEq, Prod.mk.injEq] at hw'
      right; left
      rcases walk_update hI hw hne hw'.1 hw'.2.1 with h' | h'
      · exact ⟨w, Or.inl h'⟩
      · exact ⟨w, Or.inr h'⟩
    · rw [hw] at hw'
      simp only [Option.some.injEq, Prod.mk.injEq] at hw'
      right; left
      rcases walk_update hI hw hne hw'.1 hw'.2.1 with h' | h'
      · exact ⟨w, Or.inr h'⟩
      · exact ⟨w, Or.inl h'⟩
    · right; right
      rw [hs2, C_top, C_top, h]
  · 
    intro x1 y1 w1 h
    rw [hs2, C_walk] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨hwc, a, b, hab, hv, ?_, ?_⟩
    · rw [hs2, C_top_of_eq hxa.symm]
    · rw [hs2, C_top_of_ne (by rw [hxa]; exact fun h => htne h.symm), hyb]
  · 
    rw [hs2, C_cur, ← hwc, hw_eq]; omega
  · 
    intro x' hc
    obtain ⟨hadj, hrho, hx'A, hx'D, -, -, -, -⟩ := hc
    have hvol := vol_eq hsnd (by rw [hDv]; exact ENat.natCast_ne_top r) hx'D hrho
    have h3 := l319_3a (G := G) (M := M) hadj.symm (by rw [← rho_symm, hrho, hub])
    rw [vlevelE_symm, hvol, hvx] at h3
    rw [hs2, C_cur, ← hwc]
    exact_mod_cast h3
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} {mp : ℕ}
theorem inv_init : Inv G M (init : St V) where
  snd := fun θ v h => absurd rfl h
  aeq := fun v h => absurd rfl h
  dalpha := fun v h => absurd rfl h
  undisc := fun v θ _ => rfl
  parC := fun v h => absurd rfl h
  parD := fun v h => absurd rfl h
  parf := rfl
  compA := fun v h => by
    change 2 * distA G M v < ((0 : ℕ) : ℕ∞) at h; simp at h
  compB := fun v h => by
    change vlevelV G M v < ((0 : ℕ) : ℕ∞) at h; simp at h
  topD := fun u h => absurd rfl h
  topU := fun u _ => rfl
  topT := fun u h => h rfl
  qd := fun b v p k h => by
    change _ ∈ ({((0 : ℕ), Ent.disc .f .f 0)} : Multiset (ℕ × Ent V)) at h
    rw [Multiset.mem_singleton] at h
    simp only [Prod.mk.injEq, Ent.disc.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  qdc := fun v p j _ _ h => by
    change (⊤ : ℕ∞) = j at h; exact absurd h.symm (ENat.natCast_ne_top j)
  qdf := fun _ => Multiset.mem_singleton_self _
  qe := fun b y z h => by
    change _ ∈ ({((0 : ℕ), Ent.disc .f .f 0)} : Multiset (ℕ × Ent V)) at h
    rw [Multiset.mem_singleton] at h
    simp at h
  ins := fun y z _ h => absurd rfl h
  proc := fun y z h => by
    change s(y, z) ∈ (∅ : Set (Sym2 (ExtV V))) at h; simp at h
  walk := fun x0 y0 w h => by cases h
theorem inv_step (hM : M.IsMatching) (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp)
    {s t : St V} (hI : Inv G M s) (h : Step G M mp s t) : Inv G M t := by
  cases h with
  | advance hw hQ _ => exact inv_advance hM hI hw hQ
  | discNew v p k hw hq hA => exact inv_discNew hmp hI hw hq hA
  | discOld v p k _ _ hA => exact inv_discOld hI hA
  | edge y z hw hq => exact inv_edge hI hw hq
  | walkEnd x w hw => exact inv_walkEnd hI hw
  | walkAbort x0 y0 w hw hne hb => exact absurd hb (not_bad hM hI hw hne)
  | walkStep x0 y0 w hw hne _ => exact inv_walkStep hM hmp hI hw hne
theorem final_correct (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp) {s : St V}
    (hI : Inv G M s) (hc : mp < s.cur) :
    (∀ θ v, s.D θ v = dist G M θ v) ∧ IsABT G M s.par := by
  have hdisc : ∀ v, Reach G M v → s.A v ≠ ⊤ := by
    intro v hv
    obtain ⟨n, hn⟩ := exists_nat_of_ne_top hv.ne
    have hlt := dist_lt_card ((dist_alpha (G := G) (M := M) v).trans hn)
    apply hI.compA v
    rw [hn]
    have : 2 * n < s.cur := by omega
    exact_mod_cast this
  refine ⟨fun θ v => ?_, fun v hvf hv => hI.parC v (hdisc v hv) hvf⟩
  by_cases hD : s.D θ v = ⊤
  · rw [hD]
    by_contra hne
    have hne' : dist G M θ v ≠ ⊤ := fun h => hne h.symm
    have hreach := reach_of_dist hne'
    have hA := hdisc v hreach
    rcases parity_cases (G := G) (M := M) θ v with rfl | rfl
    · rw [D_alpha hI hA] at hD; exact hreach.ne hD
    · rw [dist_beta] at hne'
      obtain ⟨n, hn⟩ := exists_nat_of_ne_top hne'
      obtain ⟨a, ha⟩ := exists_nat_of_ne_top hreach.ne
      have h1 := dist_lt_card ((dist_beta (G := G) (M := M) v).trans hn)
      have h2 := dist_lt_card ((dist_alpha (G := G) (M := M) v).trans ha)
      have hdec : Decided s v := hI.compB v (by
        rw [vlevelV_def, ha, hn]
        have : a + n < s.cur := by omega
        exact_mod_cast this)
      exact (decided_iff hI hA).1 hdec hD
  · exact hI.snd θ v hD
theorem inv_reach (hM : M.IsMatching) (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp) {s : St V}
    (hreach : Relation.ReflTransGen (Step G M mp) init s) : Inv G M s := by
  induction hreach with
  | refl => exact inv_init
  | tail _ hst ih => exact inv_step hM hmp ih hst
theorem acd_correct : S_ACD := by
  intro V _ _ G M hM mp hmp s hreach hfin
  exact final_correct hmp (inv_reach hM hmp hreach) hfin.2
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG1
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
theorem noAug' {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (h : ¬ HasAugPath M) :
    IsMaximalSAPFamily M [] :=
  ⟨⟨by simp, List.Pairwise.nil⟩, fun u v p hp => absurd ⟨u, v, p, hp.1⟩ h⟩
theorem sapSum' {N : ℕ} {G : SimpleGraph (Fin N)} (M : G.Subgraph) (A : List (List (Fin N)))
    (hA : IsDisjointSAPFamily M A) : (A.map List.length).sum ≤ N := by
  have hnd : A.flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, hA.2⟩
    obtain ⟨u, v, p, hp, rfl⟩ := hA.1 l hl
    exact hp.1.1.1.support_nodup
  rw [← List.length_flatten]
  simpa using hnd.length_le_card
theorem encDP_length {N : ℕ} (D : List (List (Fin N) × List (Fin N) × Fin N × Fin N)) :
    (encDP D).length = 1 + (D.map (fun d => 4 + (d.1.length + d.2.1.length))).sum := by
  unfold encDP
  rw [List.length_cons, List.length_flatMap]
  have : ∀ d : List (Fin N) × List (Fin N) × Fin N × Fin N,
      ([((d.2.2.1 : ℕ) : ℤ), ((d.2.2.2 : ℕ) : ℤ), (d.1.length : ℤ)] ++
        d.1.map (fun v => ((v : ℕ) : ℤ)) ++
        (d.2.1.length : ℤ) :: d.2.1.map (fun v => ((v : ℕ) : ℤ))).length =
        4 + (d.1.length + d.2.1.length) := by
    intro d; simp; omega
  simp only [this]; omega
theorem encDP' {N : ℕ} (I : DPInstance N) (D : List (List (Fin N) × List (Fin N) × Fin N × Fin N))
    (hD : I.IsDisjointFamily D) : (encDP D).length ≤ 3 * N + 1 ∧ ∀ w ∈ encDP D, 0 ≤ w ∧ w ≤ N := by
  have hnd : (D.flatMap (fun d => d.1 ++ d.2.1)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun d hd => ?_, hD.2⟩
    obtain ⟨-, h1, h2, h3⟩ := hD.1 d hd
    exact List.nodup_append.2 ⟨h1.1.2.1, h2.1.2.1, fun a ha b hb hab => h3 ha (hab ▸ hb)⟩
  have hsum : (D.map (fun d => d.1.length + d.2.1.length)).sum ≤ N := by
    have := hnd.length_le_card
    rw [List.length_flatMap] at this
    simpa using this
  have hpos : ∀ d ∈ D, 1 ≤ d.1.length ∧ 1 ≤ d.2.1.length := by
    intro d hd
    obtain ⟨-, h1, h2, -⟩ := hD.1 d hd
    exact ⟨List.length_pos_iff.2 h1.1.1, List.length_pos_iff.2 h2.1.1⟩
  have hlen : D.length ≤ N := by
    refine le_trans ?_ hsum
    have : D.length = (D.map (fun _ => 1)).sum := by simp
    rw [this]
    refine List.sum_le_sum (fun d hd => ?_)
    have := hpos d hd; omega
  have hPQ : ∀ d ∈ D, d.1.length ≤ N ∧ d.2.1.length ≤ N := by
    intro d hd
    obtain ⟨-, h1, h2, -⟩ := hD.1 d hd
    exact ⟨by simpa using h1.1.2.1.length_le_card, by simpa using h2.1.2.1.length_le_card⟩
  constructor
  · rw [encDP_length]
    have : (D.map (fun d => 4 + (d.1.length + d.2.1.length))).sum ≤
        (D.map (fun d => 3 * (d.1.length + d.2.1.length))).sum := by
      refine List.sum_le_sum (fun d hd => ?_)
      have := hpos d hd; omega
    rw [List.sum_map_mul_left] at this
    omega
  · have hv : ∀ l : List (Fin N), ∀ w ∈ l.map (fun v => ((v : ℕ) : ℤ)), 0 ≤ w ∧ w ≤ N := by
      intro l w hw
      simp only [List.mem_map] at hw
      obtain ⟨v, hv', rfl⟩ := hw
      simp at hv'
      obtain ⟨a, -, rfl⟩ := hv'
      exact ⟨by positivity, by exact_mod_cast a.2.le⟩
    unfold encDP
    rw [List.forall_mem_cons]
    refine ⟨⟨by positivity, by exact_mod_cast hlen⟩, ?_⟩
    intro w hw
    obtain ⟨d, hd, hw⟩ := List.mem_flatMap.1 hw
    have h2 := hPQ d hd
    rcases List.mem_append.1 hw with hw | hw
    · rcases List.mem_append.1 hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨by positivity, by exact_mod_cast d.2.2.1.2.le⟩
        · exact ⟨by positivity, by exact_mod_cast d.2.2.2.2.le⟩
        · exact ⟨by positivity, by exact_mod_cast h2.1⟩
      · exact hv _ _ hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨by positivity, by exact_mod_cast h2.2⟩
      · exact hv _ _ hw
section ext
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
def liftW : ∀ {a b : V}, G.Walk a b → (extGraph G M).Walk (.orig a) (.orig b)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (show (extGraph G M).Adj (.orig _) (.orig _) from h) (liftW p)
theorem support_liftW {a b : V} (p : G.Walk a b) :
    (liftW (M := M) p).support = p.support.map ExtV.orig := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftW, ih]
theorem length_liftW {a b : V} (p : G.Walk a b) : (liftW (M := M) p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftW, ih]
theorem isPath_liftW {a b : V} (p : G.Walk a b) : (liftW (M := M) p).IsPath ↔ p.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, support_liftW]
  exact List.nodup_map_iff (fun _ _ h => ExtV.orig.inj h)
theorem nadj_f_orig (u : V) : ¬ (extGraph G M).Adj .f (.orig u) := fun h => h
theorem mem_EM_orig (a b : V) : s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ M.Adj a b := by
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨w, -, he⟩)
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; exact h
      · cases h1; cases h2; exact h.symm
    · simp at he
  · intro h; exact Or.inl ⟨a, b, h, rfl⟩
theorem altOff_liftW {a b : V} (p : G.Walk a b) (c : ℕ) :
    AltOff (extMatching G M) c (liftW (M := M) p) ↔ AltOff M.edgeSet c p := by
  induction p generalizing c with
  | nil => exact Iff.rfl
  | cons h q ih =>
    simp only [liftW]
    rw [altOff_cons, altOff_cons, ih, mem_EM_orig]; rfl
theorem aux_next {c : V} {y : ExtV V} (r : (extGraph G M).Walk (.aux c) y)
    (hy : ∀ d, y ≠ .aux d) : ExtV.f ∈ r.support ∨ ExtV.orig c ∈ r.support := by
  cases r with
  | nil => exact absurd rfl (hy c)
  | cons h2 r2 =>
    rename_i v2
    cases v2 with
    | f => left; exact List.mem_cons_of_mem _ r2.start_mem_support
    | orig d =>
      right
      exact List.mem_cons_of_mem _ (h2.1 ▸ r2.start_mem_support)
    | aux d => exact absurd h2 (fun h => h)
theorem pull_aux {x y : ExtV V} (r : (extGraph G M).Walk x y) :
    ∀ (a b : V) (hx : x = .orig a) (hy : y = .orig b), r.IsPath → ExtV.f ∉ r.support →
      ∃ p : G.Walk a b, (liftW p).copy hx.symm hy.symm = r := by
  induction r with
  | nil =>
    intro a b hx hy _ _
    subst hx; cases hy
    exact ⟨Walk.nil, rfl⟩
  | @cons x v y h r ih =>
    intro a b hx hy hpath hf
    subst hx hy
    rw [Walk.cons_isPath_iff] at hpath
    rw [Walk.support_cons, List.mem_cons, not_or] at hf
    cases v with
    | f => exact absurd r.start_mem_support hf.2
    | orig c =>
      obtain ⟨p, hp⟩ := ih c b rfl rfl hpath.1 hf.2
      refine ⟨Walk.cons (show G.Adj a c from h) p, ?_⟩
      subst hp; rfl
    | aux c =>
      rcases aux_next r (fun d h => by cases h) with hm | hm
      · exact (hf.2 hm).elim
      · exact (hpath.2 (h.1 ▸ hm)).elim
theorem pull {a b : V} (r : (extGraph G M).Walk (.orig a) (.orig b)) (hr : r.IsPath)
    (hf : ExtV.f ∉ r.support) : ∃ p : G.Walk a b, liftW p = r := by
  obtain ⟨p, hp⟩ := pull_aux r a b rfl rfl hr hf
  exact ⟨p, hp⟩
theorem len_ge_two (u : V) (p : (extGraph G M).Walk .f (.orig u)) : 2 ≤ p.length := by
  cases p with
  | cons h q =>
    cases q with
    | nil => exact absurd h (nadj_f_orig u)
    | cons h' q' => simp
theorem AP_free (u : V) (hu : IsNeutral M u) :
    ∃ p : (extGraph G M).Walk .f (.orig u), AP p ∧ p.length = 2 := by
  have h1 : (extGraph G M).Adj .f (.aux u) := hu
  have h2 : (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ⟨?_, ?_⟩, rfl⟩
  · simp [Walk.cons_isPath_iff]
  · refine ⟨?_, ?_, trivial⟩
    · simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
    · simp only [zero_add, Nat.one_mod, iff_true]; exact Or.inr ⟨u, hu, rfl⟩
theorem freeDist' [Finite V] (u : V) (hu : IsNeutral M u) :
    dist G M .even (.orig u) = 2 ∧ 3 ≤ dist G M .odd (.orig u) := by
  obtain ⟨p, hp, hl⟩ := AP_free u hu
  constructor
  · apply le_antisymm
    · have := dist_le (θ := .even) p hp (by rw [hl]; rfl)
      rw [hl] at this; exact_mod_cast this
    · rw [dist_def']
      exact le_iInf fun q => le_iInf fun _ => by exact_mod_cast len_ge_two u q
  · rw [dist_def']
    refine le_iInf fun q => le_iInf fun ⟨_, hpar⟩ => ?_
    have h1 := len_ge_two u q
    have h2 := (parityOf_eq_odd_iff _).1 hpar
    have : 3 ≤ q.length := by omega
    exact_mod_cast this
theorem hasAug' (hM : M.IsMatching) :
    HasAugPath M ↔ ∃ u, IsNeutral M u ∧ dist G M .odd (.orig u) < ⊤ := by
  constructor
  · rintro ⟨u, v, p, ⟨⟨hpath, halt⟩, hne, hu, hv⟩⟩
    have hhd : ∀ e ∈ p.edges.head?, e ∉ M.edgeSet := by
      intro e he hm
      cases p with
      | nil => simp at he
      | cons h q =>
        simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        exact hu _ hm (Sym2.mem_mk_left _ _)
    have hp0 : AltOff M.edgeSet 0 p := ((isAlternatingWrt_iff_of_head p hhd).1 halt).2
    have hodd : p.length % 2 = 1 := by
      have hr : AltOff M.edgeSet (p.length + 1) p.reverse := by
        rw [altOff_reverse]
        exact (altOff_congr p (by omega)).1 hp0
      generalize p.reverse = r at hr
      cases r with
      | nil => exact absurd rfl hne
      | cons h q =>
        have := hr.1
        rename_i w
        have hn : s(v, w) ∉ M.edgeSet := fun hm => hv _ hm (Sym2.mem_mk_left _ _)
        by_contra hc
        exact hn (this.2 (by omega))
    have h1 : (extGraph G M).Adj .f (.aux u) := hu
    have h2 : (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
    let q : (extGraph G M).Walk .f (.orig v) := Walk.cons h1 (Walk.cons h2 (liftW p))
    have hq : AP q := by
      refine ⟨?_, ?_⟩
      · simp only [q, Walk.cons_isPath_iff, Walk.support_cons, List.mem_cons, support_liftW,
          List.mem_map, not_or, not_exists, not_and, isPath_liftW]
        refine ⟨⟨hpath, fun x _ h => ?_⟩, by simp, ?_⟩
        · cases h
        · intro x _ h; cases h
      · refine ⟨?_, ?_, ?_⟩
        · simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
        · simp only [zero_add, Nat.one_mod, iff_true]; exact Or.inr ⟨u, hu, rfl⟩
        · rw [altOff_liftW]; exact (altOff_congr p (by omega)).1 hp0
    refine ⟨v, hv, lt_of_le_of_lt (dist_le q hq ?_) (ENat.natCast_lt_top _)⟩
    simp only [q, Walk.length_cons, length_liftW]
    rw [parityOf_eq_odd_iff]; omega
  · rintro ⟨u, hu, hlt⟩
    obtain ⟨q, hAP, hpar, -⟩ := dist_attain hlt
    cases q with
    | cons h1 q1 =>
      rename_i v1
      cases v1 with
      | f => exact absurd h1 (fun h => h)
      | orig _ => exact absurd h1 (fun h => h)
      | aux w =>
        cases q1 with
        | cons h2 q2 =>
          rename_i v2
          cases v2 with
          | f =>
            have hpath := hAP.1
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hpath
            exact absurd (by simp) hpath.2
          | aux _ => exact absurd h2 (fun h => h)
          | orig w' =>
            have hww := h2.1
            subst hww
            have hpath := hAP.1
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hpath
            have hf : ExtV.f ∉ q2.support := fun hm => hpath.2 (by simp [hm])
            obtain ⟨p, rfl⟩ := pull q2 hpath.1.1 hf
            have hpp : p.IsPath := (isPath_liftW p).1 hpath.1.1
            have halt : AltOff M.edgeSet 0 p := by
              have := hAP.2.2.2
              rw [altOff_liftW] at this
              exact (altOff_congr p (by omega)).1 this
            have hodd : p.length % 2 = 1 := by
              have := (parityOf_eq_odd_iff _).1 hpar
              simp only [Walk.length_cons, length_liftW] at this
              omega
            have hne : w ≠ u := by
              rintro rfl
              rw [Walk.isPath_iff_eq_nil] at hpp
              subst hpp; simp at hodd
            exact ⟨w, u, p, ⟨⟨hpp, hpp.isTrail, chain_of_altOff p 0 halt⟩, hne, h1, hu⟩⟩
end ext
end ForgetAlt.FA.MG1
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG1
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
theorem pw_or {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact Or.inl (h.1 _ hb)
    · exact Or.inr (h.1 _ ha)
    · exact ih h.2 ha hb
theorem sym2_orig {W : Type} {a b c d : W}
    (h : s(ExtV.orig a, ExtV.orig b) = s(ExtV.orig c, ExtV.orig d)) : s(a, b) = s(c, d) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ExtV.orig.inj h1, ExtV.orig.inj h2]
  · rw [ExtV.orig.inj h1, ExtV.orig.inj h2, Sym2.eq_swap]
section inst
variable {N : ℕ} (y : AugInstance N)
theorem graph_adj_iff (hl : ∀ e ∈ y.edges, e.1 ≠ e.2.1) (a b : Fin N) :
    y.graph.Adj a b ↔ ∃ d ∈ y.edges, s(d.1, d.2.1) = s(a, b) := by
  simp only [AugInstance.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩⟩
    · exact ⟨d, hd, rfl⟩
    · exact ⟨d, hd, Sym2.eq_swap⟩
  · rintro ⟨d, hd, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hl d hd, Or.inl ⟨d, hd, rfl, rfl⟩⟩
    · exact ⟨(hl d hd).symm, Or.inr ⟨d, hd, rfl, rfl⟩⟩
theorem match_adj_iff (a b : Fin N) :
    y.matching.Adj a b ↔ a ≠ b ∧ ∃ d ∈ y.edges, d.2.2 = true ∧ s(d.1, d.2.1) = s(a, b) := by
  show y.matchGraph.Adj a b ↔ _
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨d, hd, hf, rfl, rfl⟩ | ⟨d, hd, hf, rfl, rfl⟩⟩
    · exact ⟨hne, d, hd, hf, rfl⟩
    · exact ⟨hne, d, hd, hf, Sym2.eq_swap⟩
  · rintro ⟨hne, d, hd, hf, he⟩
    refine ⟨hne, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨d, hd, hf, rfl, rfl⟩
    · exact Or.inr ⟨d, hd, hf, rfl, rfl⟩
theorem valid_isMatching (hy : y.Valid) : y.matching.IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, fun w' hw' => ?_⟩
  obtain ⟨-, d, hd, hf, he⟩ := (match_adj_iff y v w).1 hw
  obtain ⟨-, d', hd', hf', he'⟩ := (match_adj_iff y v w').1 hw'
  by_cases hdd : d' = d
  · subst hdd
    rw [he] at he'
    exact (Sym2.congr_right.1 he').symm
  · exfalso
    have hm : d ∈ y.edges.filter (fun e => e.2.2) := List.mem_filter.2 ⟨hd, hf⟩
    have hm' : d' ∈ y.edges.filter (fun e => e.2.2) := List.mem_filter.2 ⟨hd', hf'⟩
    have hv1 : v = d.1 ∨ v = d.2.1 := by
      have : v ∈ s(d.1, d.2.1) := he ▸ Sym2.mem_mk_left _ _
      simpa using this
    have hv2 : v = d'.1 ∨ v = d'.2.1 := by
      have : v ∈ s(d'.1, d'.2.1) := he' ▸ Sym2.mem_mk_left _ _
      simpa using this
    rcases pw_or hy.2.2 hm hm' (Ne.symm hdd) with h | h <;>
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2 <;> simp_all
theorem flag_of_madj (hy : y.Valid) {d : Fin N × Fin N × Bool} (hd : d ∈ y.edges)
    (h : y.matching.Adj d.1 d.2.1) : d.2.2 = true := by
  obtain ⟨-, d', hd', hf', he⟩ := (match_adj_iff y _ _).1 h
  by_cases hdd : d' = d
  · subst hdd; exact hf'
  · rcases pw_or hy.2.1 hd' hd hdd with h | h
    · exact absurd he h
    · exact absurd he.symm h
end inst
section relabel
variable {n : ℕ} (x : AugInstance n)
theorem rl_inj {a b : Fin n} (ha : a ∈ vertsOf x) (h : rl x a = rl x b) : a = b :=
  (List.idxOf_inj ha).1 h
theorem x0_length : (x0 x).edges.length = x.edges.length := by simp [x0]
theorem mem_x0 {d : Fin (n0 x) × Fin (n0 x) × Bool} (hd : d ∈ (x0 x).edges) :
    ∃ e ∈ x.edges, d.1.1 = rl x e.1 ∧ d.2.1.1 = rl x e.2.1 ∧ d.2.2 = e.2.2 := by
  simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd
  obtain ⟨e, he, rfl⟩ := hd
  exact ⟨e, he, rfl, rfl, rfl⟩
theorem rl_sym2 {a b c d : Fin n} (ha : a ∈ vertsOf x) (hb : b ∈ vertsOf x)
    (h : s(rl x a, rl x b) = s(rl x c, rl x d)) : s(a, b) = s(c, d) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [rl_inj x ha h1, rl_inj x hb h2]
  · rw [rl_inj x ha h1, rl_inj x hb h2, Sym2.eq_swap]
theorem x0_noloop (hx : x.Valid) : ∀ d ∈ (x0 x).edges, d.1 ≠ d.2.1 := by
  intro d hd heq
  obtain ⟨e, he, h1, h2, -⟩ := mem_x0 x hd
  apply hx.1 e he
  apply rl_inj x (mem_vertsOf_of_edge he).1
  rw [← h1, ← h2, heq]
theorem attach_pw {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    l.attach.Pairwise (fun a b => R a.1 b.1) := by
  rw [← List.pairwise_map (f := Subtype.val), List.attach_map_subtype_val]; exact h
theorem x0_distinct (hx : x.Valid) :
    (x0 x).edges.Pairwise (fun e e' => s(e.1, e.2.1) ≠ s(e'.1, e'.2.1)) := by
  unfold x0
  rw [List.pairwise_map]
  refine (attach_pw hx.2.1).imp_of_mem (fun {a b} _ _ hne heq => hne ?_)
  have h' : s(rl x a.1.1, rl x a.1.2.1) = s(rl x b.1.1, rl x b.1.2.1) := by
    have := congrArg (Sym2.map Fin.val) heq
    simpa using this
  exact rl_sym2 x (mem_vertsOf_of_edge a.2).1 (mem_vertsOf_of_edge a.2).2 h'
theorem x0_valid (hx : x.Valid) : (x0 x).Valid := by
  refine ⟨x0_noloop x hx, x0_distinct x hx, ?_⟩
  have h3 := hx.2.2
  rw [List.pairwise_filter] at h3 ⊢
  unfold x0
  rw [List.pairwise_map]
  refine (attach_pw h3).imp_of_mem (fun {a b} _ _ hab hfa hfb => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hab hfa hfb
  have ma := mem_vertsOf_of_edge a.2
  have mb := mem_vertsOf_of_edge b.2
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_⟩ <;>
    first
    | exact rl_inj x ma.1 (congrArg Fin.val h)
    | exact rl_inj x ma.2 (congrArg Fin.val h)
theorem M0_isMatching (hx : x.Valid) : (M0 x).IsMatching := valid_isMatching _ (x0_valid x hx)
theorem G0_adj_iff (hx : x.Valid) (a b : Fin (n0 x)) :
    (G0 x).Adj a b ↔ ∃ d ∈ (x0 x).edges, s(d.1, d.2.1) = s(a, b) :=
  graph_adj_iff _ (x0_noloop x hx) a b
theorem nodup_foldl_addV (l acc : List (Fin n)) (h : acc.Nodup) : (l.foldl addV acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    apply ih
    unfold addV
    split_ifs with ha
    · exact h
    · exact h.append (List.nodup_singleton a) (by simpa using ha)
theorem vertsOf_nodup : (vertsOf x).Nodup := nodup_foldl_addV _ _ List.nodup_nil
theorem n0_le_n : n0 x ≤ n := by
  have := (vertsOf_nodup x).length_le_card
  simpa [n0] using this
theorem endpts_length : (endpts x).length = 2 * x.edges.length := by
  unfold endpts
  induction x.edges with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons] at ih ⊢; omega
theorem n0_le_2m : n0 x ≤ 2 * x.edges.length := by
  rw [← endpts_length]
  apply List.Subperm.length_le
  apply List.subperm_of_subset (vertsOf_nodup x)
  intro v hv
  simpa [vertsOf, mem_foldl_addV] using hv
end relabel
section idx
variable {N : ℕ}
theorem extIdx_inj {X Y : ExtV (Fin N)} : extIdx X = extIdx Y ↔ X = Y := by
  constructor
  · intro h
    rcases X with _ | a | a <;> rcases Y with _ | b | b <;> simp only [extIdx] at h
    · rfl
    · have := b.2; omega
    · have := b.2; omega
    · have := a.2; omega
    · rw [Fin.ext h]
    · have := a.2; omega
    · have := a.2; omega
    · have := a.2; omega
    · rw [Fin.ext (by omega : a.1 = b.1)]
  · rintro rfl; rfl
theorem extIdx_lt (X : ExtV (Fin N)) : extIdx X < 2 * N + 1 := by
  rcases X with _ | a | a <;> simp only [extIdx]
  · omega
  · have := a.2; omega
  · have := a.2; omega
theorem extIdx_eV {i : ℕ} (hi : i < 2 * N + 1) : extIdx (eV N i) = i := by
  unfold eV
  rw [dif_pos hi]
  unfold extOfIdx
  simp only
  split_ifs with h1 h2
  · rfl
  · simp only [extIdx]; omega
  · simp only [extIdx]; omega
theorem eV_extIdx (X : ExtV (Fin N)) : eV N (extIdx X) = X :=
  extIdx_inj.1 (extIdx_eV (extIdx_lt X))
end idx
section slots
variable {n : ℕ} (x : AugInstance n)
theorem slot_lt {e : ℕ} (he : e < x.edges.length) :
    xu x e = extIdx (ExtV.orig ((x0 x).edges[e]'(by rw [x0_length]; exact he)).1) ∧
    xv x e = extIdx (ExtV.orig ((x0 x).edges[e]'(by rw [x0_length]; exact he)).2.1) ∧
    xm x e = ((x0 x).edges[e]'(by rw [x0_length]; exact he)).2.2 := by
  have h' : e < (x0 x).edges.length := by rw [x0_length]; exact he
  unfold xu xv xm
  rw [List.getElem?_eq_getElem h']
  exact ⟨rfl, rfl, rfl⟩
theorem getElem?_none {e : ℕ} (he : x.edges.length ≤ e) : (x0 x).edges[e]? = none :=
  List.getElem?_eq_none (by rw [x0_length]; exact he)
theorem slot_even (k : ℕ) (hk : k < n0 x) :
    xu x (x.edges.length + 2 * k) = extIdx (ExtV.f : ExtV (Fin (n0 x))) ∧
    xv x (x.edges.length + 2 * k) = extIdx (ExtV.aux (⟨k, hk⟩ : Fin (n0 x))) ∧
    xm x (x.edges.length + 2 * k) = false := by
  have h1 : (x.edges.length + 2 * k - x.edges.length) % 2 = 0 := by omega
  have h2 : (x.edges.length + 2 * k - x.edges.length) / 2 = k := by omega
  unfold xu xv xm
  rw [getElem?_none x (by omega)]
  simp [h1, h2, extIdx]
theorem slot_odd (k : ℕ) (hk : k < n0 x) :
    xu x (x.edges.length + 2 * k + 1) = extIdx (ExtV.aux (⟨k, hk⟩ : Fin (n0 x))) ∧
    xv x (x.edges.length + 2 * k + 1) = extIdx (ExtV.orig (⟨k, hk⟩ : Fin (n0 x))) ∧
    xm x (x.edges.length + 2 * k + 1) = true := by
  have h1 : (x.edges.length + 2 * k + 1 - x.edges.length) % 2 = 1 := by omega
  have h2 : (x.edges.length + 2 * k + 1 - x.edges.length) / 2 = k := by omega
  unfold xu xv xm
  rw [getElem?_none x (by omega)]
  simp [h1, h2, extIdx]
theorem xp_even (k : ℕ) (hk : k < n0 x) :
    xp x (x.edges.length + 2 * k) ↔ IsNeutral (M0 x) ⟨k, hk⟩ := by
  unfold xp isFree
  have h2 : (x.edges.length + 2 * k - x.edges.length) / 2 = k := by omega
  rw [h2]
  constructor
  · rintro (h | ⟨-, _, h⟩)
    · omega
    · exact h
  · intro h; exact Or.inr ⟨by unfold mE; omega, hk, h⟩
theorem xp_odd (k : ℕ) (hk : k < n0 x) :
    xp x (x.edges.length + 2 * k + 1) ↔ IsNeutral (M0 x) ⟨k, hk⟩ := by
  unfold xp isFree
  have h2 : (x.edges.length + 2 * k + 1 - x.edges.length) / 2 = k := by omega
  rw [h2]
  constructor
  · rintro (h | ⟨-, _, h⟩)
    · omega
    · exact h
  · intro h; exact Or.inr ⟨by unfold mE; omega, hk, h⟩
theorem slot_cases {e : ℕ} (he : e < mE x) :
    e < x.edges.length ∨ ∃ k, ∃ hk : k < n0 x,
      e = x.edges.length + 2 * k ∨ e = x.edges.length + 2 * k + 1 := by
  unfold mE at he
  by_cases h : e < x.edges.length
  · exact Or.inl h
  · right
    refine ⟨(e - x.edges.length) / 2, by omega, by omega⟩
end slots
section rep
variable {n : ℕ} (x : AugInstance n)
theorem adj_iff (hx : x.Valid) (X Y : ExtV (Fin (n0 x))) :
    (extGraph (G0 x) (M0 x)).Adj X Y ↔ ∃ e < mE x, xp x e ∧
      ((xu x e = extIdx X ∧ xv x e = extIdx Y) ∨ (xu x e = extIdx Y ∧ xv x e = extIdx X)) := by
  constructor
  · intro h
    rcases X with _ | a | a <;> rcases Y with _ | b | b
    · exact (h : False).elim
    · exact (h : False).elim
    · 
      have h' : IsNeutral (M0 x) b := h
      refine ⟨x.edges.length + 2 * b.1, by unfold mE; omega, (xp_even x b.1 b.2).2 h', Or.inl ?_⟩
      exact ⟨(slot_even x b.1 b.2).1, (slot_even x b.1 b.2).2.1⟩
    · exact (h : False).elim
    · 
      have h' : (G0 x).Adj a b := h
      obtain ⟨d, hd, he⟩ := (G0_adj_iff x hx a b).1 h'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hi' : i < x.edges.length := by rw [← x0_length]; exact hi
      refine ⟨i, by unfold mE; omega, Or.inl hi', ?_⟩
      obtain ⟨h1, h2, -⟩ := slot_lt x hi'
      rw [h1, h2]
      rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; rw [e1, e2]; exact ⟨rfl, rfl⟩
      · right; rw [e1, e2]; exact ⟨rfl, rfl⟩
    · 
      obtain ⟨hba, h'⟩ := (h : b = a ∧ IsNeutral (M0 x) b)
      subst hba
      refine ⟨x.edges.length + 2 * b.1 + 1, by unfold mE; omega, (xp_odd x b.1 b.2).2 h', Or.inr ?_⟩
      exact ⟨(slot_odd x b.1 b.2).1, (slot_odd x b.1 b.2).2.1⟩
    · 
      have h' : IsNeutral (M0 x) a := h
      refine ⟨x.edges.length + 2 * a.1, by unfold mE; omega, (xp_even x a.1 a.2).2 h', Or.inr ?_⟩
      exact ⟨(slot_even x a.1 a.2).1, (slot_even x a.1 a.2).2.1⟩
    · 
      obtain ⟨hab, h'⟩ := (h : a = b ∧ IsNeutral (M0 x) a)
      subst hab
      refine ⟨x.edges.length + 2 * a.1 + 1, by unfold mE; omega, (xp_odd x a.1 a.2).2 h', Or.inl ?_⟩
      exact ⟨(slot_odd x a.1 a.2).1, (slot_odd x a.1 a.2).2.1⟩
    · exact (h : False).elim
  · rintro ⟨e, he, hp, h⟩
    rcases slot_cases x he with hlt | ⟨k, hk, rfl | rfl⟩
    · obtain ⟨h1, h2, -⟩ := slot_lt x hlt
      rw [h1, h2, extIdx_inj, extIdx_inj, extIdx_inj, extIdx_inj] at h
      have hd := List.getElem_mem (l := (x0 x).edges) (by rw [x0_length]; exact hlt)
      set d := (x0 x).edges[e]'(by rw [x0_length]; exact hlt)
      have hadj : (G0 x).Adj d.1 d.2.1 := (G0_adj_iff x hx _ _).2 ⟨d, hd, rfl⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · obtain ⟨h1, h2, -⟩ := slot_even x k hk
      rw [h1, h2, extIdx_inj, extIdx_inj, extIdx_inj, extIdx_inj] at h
      have hn := (xp_even x k hk).1 hp
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      · exact hn
    · obtain ⟨h1, h2, -⟩ := slot_odd x k hk
      rw [h1, h2, extIdx_inj, extIdx_inj, extIdx_inj, extIdx_inj] at h
      have hn := (xp_odd x k hk).1 hp
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hn⟩
      · exact ⟨rfl, hn⟩
theorem sym2_extIdx {A B C D : ExtV (Fin (n0 x))}
    (h : s(extIdx A, extIdx B) = s(extIdx C, extIdx D)) : s(A, B) = s(C, D) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [extIdx_inj.1 h1, extIdx_inj.1 h2]
  · rw [extIdx_inj.1 h1, extIdx_inj.1 h2, Sym2.eq_swap]
theorem extRep' (hx : x.Valid) :
    (∀ i j, i < 2 * n0 x + 1 → j < 2 * n0 x + 1 →
      ((extGraph (G0 x) (M0 x)).Adj (eV (n0 x) i) (eV (n0 x) j) ↔
        ∃ e < mE x, xp x e ∧ ((xu x e = i ∧ xv x e = j) ∨ (xu x e = j ∧ xv x e = i)))) ∧
    (∀ e < mE x, xp x e → xu x e < 2 * n0 x + 1 ∧ xv x e < 2 * n0 x + 1 ∧ xu x e ≠ xv x e ∧
      (xm x e = true ↔ s(eV (n0 x) (xu x e), eV (n0 x) (xv x e)) ∈ extMatching (G0 x) (M0 x))) ∧
    (∀ e e', e < mE x → e' < mE x → xp x e → xp x e' →
      s(xu x e, xv x e) = s(xu x e', xv x e') → e = e') := by
  refine ⟨fun i j hi hj => ?_, fun e he hp => ?_, fun e e' he he' hp hp' hs => ?_⟩
  · rw [adj_iff x hx, extIdx_eV hi, extIdx_eV hj]
  · rcases slot_cases x he with hlt | ⟨k, hk, rfl | rfl⟩
    · obtain ⟨h1, h2, h3⟩ := slot_lt x hlt
      have hd := List.getElem_mem (l := (x0 x).edges) (by rw [x0_length]; exact hlt)
      set d := (x0 x).edges[e]'(by rw [x0_length]; exact hlt)
      rw [h1, h2, h3, eV_extIdx, eV_extIdx, mem_EM_orig]
      refine ⟨extIdx_lt _, extIdx_lt _, fun h => x0_noloop x hx d hd ?_, ?_⟩
      · exact ExtV.orig.inj (extIdx_inj.1 h)
      · constructor
        · intro hf
          exact (match_adj_iff _ _ _).2 ⟨x0_noloop x hx d hd, d, hd, hf, rfl⟩
        · exact flag_of_madj _ (x0_valid x hx) hd
    · obtain ⟨h1, h2, h3⟩ := slot_even x k hk
      rw [h1, h2, h3, eV_extIdx, eV_extIdx]
      refine ⟨extIdx_lt _, extIdx_lt _, fun h => by have h' := extIdx_inj.1 h; simp at h', ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact f_edge_not_mem
    · obtain ⟨h1, h2, h3⟩ := slot_odd x k hk
      rw [h1, h2, h3, eV_extIdx, eV_extIdx]
      refine ⟨extIdx_lt _, extIdx_lt _, fun h => by have h' := extIdx_inj.1 h; simp at h', ?_⟩
      simp only [true_iff]
      exact Or.inr ⟨_, (xp_odd x k hk).1 hp, rfl⟩
  · have hdist := x0_distinct x hx
    rcases slot_cases x he with hlt | ⟨k, hk, rfl | rfl⟩ <;>
      rcases slot_cases x he' with hlt' | ⟨k', hk', rfl | rfl⟩
    · obtain ⟨h1, h2, -⟩ := slot_lt x hlt
      obtain ⟨h1', h2', -⟩ := slot_lt x hlt'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      have hs'' := sym2_orig hs'
      rw [List.pairwise_iff_getElem] at hdist
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt2 | hlt2
      · exact hdist e e' _ _ hlt2 hs''
      · exact hdist e' e _ _ hlt2 hs''.symm
    · obtain ⟨h1, h2, -⟩ := slot_lt x hlt
      obtain ⟨h1', h2', -⟩ := slot_even x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_lt x hlt
      obtain ⟨h1', h2', -⟩ := slot_odd x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_even x k hk
      obtain ⟨h1', h2', -⟩ := slot_lt x hlt'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_even x k hk
      obtain ⟨h1', h2', -⟩ := slot_even x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
      omega
    · obtain ⟨h1, h2, -⟩ := slot_even x k hk
      obtain ⟨h1', h2', -⟩ := slot_odd x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_odd x k hk
      obtain ⟨h1', h2', -⟩ := slot_lt x hlt'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_odd x k hk
      obtain ⟨h1', h2', -⟩ := slot_even x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
    · obtain ⟨h1, h2, -⟩ := slot_odd x k hk
      obtain ⟨h1', h2', -⟩ := slot_odd x k' hk'
      rw [h1, h2, h1', h2'] at hs
      have hs' := sym2_extIdx x hs
      simp at hs'
      omega
end rep
end ForgetAlt.FA.MG1
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG1
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
section abd
variable {V : Type} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
omit [Finite V] in
theorem abd_lt (_hM : M.IsMatching) {u u' : ExtV V} (h : abdArc G M u u') :
    distA G M u' < distA G M u := by
  obtain ⟨-, q, hadj, hAP, -, hl⟩ := h
  rw [isAltPath_iff_AP, AP_concat_iff] at hAP
  have h1 := distA_le_length q hAP.1
  rw [← hl, Walk.length_concat]
  exact lt_of_le_of_lt h1 (by exact_mod_cast Nat.lt_succ_self _)
omit [Finite V] in
theorem abd_not_both (hM : M.IsMatching) {u u' : ExtV V} (h : abdArc G M u u')
    (h' : abdArc G M u' u) : False :=
  lt_asymm (abd_lt hM h) (abd_lt hM h')
omit [Finite V] in
theorem abd_adj {u u' : ExtV V} (h : abdArc G M u u') : (extGraph G M).Adj u' u := by
  obtain ⟨-, q, hadj, -⟩ := h
  exact hadj
theorem distA_free (u : V) (hu : IsNeutral M u) : distA G M (.orig u) = 2 := by
  obtain ⟨h1, h2⟩ := freeDist' (G := G) (M := M) u hu
  unfold distA
  rw [h1]
  exact min_eq_right (le_trans (by norm_num) h2)
theorem free_sink (u : V) (hu : IsNeutral M u) (y : V) : ¬ abdArc G M (.orig u) (.orig y) := by
  rintro ⟨-, q, hadj, -, -, hl⟩
  rw [distA_free u hu, Walk.length_concat] at hl
  have h2 := len_ge_two y q
  have : q.length + 1 = 2 := by exact_mod_cast hl
  omega
end abd
section dp
variable {n : ℕ} (x : AugInstance n)
theorem mem_arcs {a b : Fin (n0 x)} :
    (a, b) ∈ (dpInst x).arcs ↔ ∃ d ∈ (x0 x).edges, arcOf x d = some (a, b) := by
  simp only [dpInst, List.mem_filterMap]
theorem mem_bridges {a b : Fin (n0 x)} :
    (a, b) ∈ (dpInst x).bridges ↔ ∃ d ∈ (x0 x).edges, bridgeOf x d = some (a, b) := by
  simp only [dpInst, List.mem_filterMap]
theorem arcOf_some {d : Fin (n0 x) × Fin (n0 x) × Bool} {p : Fin (n0 x) × Fin (n0 x)}
    (h : arcOf x d = some p) :
    h0Adj (G0 x) (M0 x) p.1 p.2 ∧ s(p.1, p.2) = s(d.1, d.2.1) := by
  unfold arcOf at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨h1, rfl⟩
  · cases h; exact ⟨h2, Sym2.eq_swap⟩
theorem bridgeOf_some {d : Fin (n0 x) × Fin (n0 x) × Bool} {p : Fin (n0 x) × Fin (n0 x)}
    (h : bridgeOf x d = some p) :
    HasAugPath (M0 x) ∧ InEc (G0 x) (M0 x) d.1 d.2.1 ∧ p = (d.1, d.2.1) := by
  unfold bridgeOf at h
  split_ifs at h with h1
  · cases h; exact ⟨h1.1, h1.2, rfl⟩
theorem arc_iff (hx : x.Valid) (a b : Fin (n0 x)) :
    (dpInst x).arc a b ↔ h0Adj (G0 x) (M0 x) a b := by
  have hM := M0_isMatching x hx
  unfold DPInstance.arc
  rw [mem_arcs]
  constructor
  · rintro ⟨d, -, hd⟩
    exact (arcOf_some x hd).1
  · intro h
    have hadj : (G0 x).Adj b a := abd_adj h
    obtain ⟨d, hd, he⟩ := (G0_adj_iff x hx b a).1 hadj
    refine ⟨d, hd, ?_⟩
    unfold arcOf
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · 
      rw [h1, h2]
      rw [if_neg (fun h' => abd_not_both hM h h'),
        if_pos (show abdArc (G0 x) (M0 x) (.orig a) (.orig b) from h)]
    · rw [h1, h2, if_pos (show abdArc (G0 x) (M0 x) (.orig a) (.orig b) from h)]
theorem arc_eq (hx : x.Valid) : (dpInst x).arc = h0Adj (G0 x) (M0 x) := by
  funext a b; exact propext (arc_iff x hx a b)
theorem transGen_lt (hx : x.Valid) {a b : Fin (n0 x)} (h : Relation.TransGen (dpInst x).arc a b) :
    distA (G0 x) (M0 x) (.orig b) < distA (G0 x) (M0 x) (.orig a) := by
  have hM := M0_isMatching x hx
  induction h with
  | single h => exact abd_lt hM ((arc_iff x hx _ _).1 h)
  | tail _ h ih => exact lt_trans (abd_lt hM ((arc_iff x hx _ _).1 h)) ih
theorem mem_sinkSet (u : Fin (n0 x)) : u ∈ (dpInst x).sinkSet ↔ IsNeutral (M0 x) u := by
  simp [dpInst]
theorem InEc_symm (G : SimpleGraph (Fin (n0 x))) (M : G.Subgraph) (y z : Fin (n0 x)) :
    InEc G M y z ↔ InEc G M z y := by
  unfold InEc; rw [Sym2.eq_swap]
theorem dpValid' (hx : x.Valid) : (dpInst x).Valid := by
  have hdist := x0_distinct x hx
  have hnl := x0_noloop x hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine hdist.filterMap _ (fun d d' hne p hp p' hp' heq => hne ?_)
    subst heq
    rw [← (arcOf_some x hp).2, ← (arcOf_some x hp').2]
  · intro a h
    exact lt_irrefl _ (transGen_lt x hx h)
  · intro u hu y hy
    rw [mem_sinkSet] at hu
    exact free_sink u hu y ((arc_iff x hx _ _).1 hy)
  · refine hdist.filterMap _ (fun d d' hne p hp p' hp' heq => hne ?_)
    subst heq
    rw [(bridgeOf_some x hp).2.2] at hp'
    have := (bridgeOf_some x hp').2.2
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  · intro p hp
    obtain ⟨d, hd, h⟩ := List.mem_filterMap.1 hp
    rw [(bridgeOf_some x h).2.2]
    exact hnl d hd
  · intro p hp hp2
    obtain ⟨d, hd, h⟩ := List.mem_filterMap.1 hp
    obtain ⟨d', hd', h'⟩ := List.mem_filterMap.1 hp2
    have e1 := (bridgeOf_some x h).2.2
    have e2 := (bridgeOf_some x h').2.2
    rw [e1] at e2
    simp only [Prod.mk.injEq] at e2
    by_cases hdd : d = d'
    · subst hdd
      exact hnl d hd e2.2
    · have hs : s(d.1, d.2.1) = s(d'.1, d'.2.1) := by
        rw [← e2.1, ← e2.2]; exact Sym2.eq_swap
      rcases pw_or hdist hd hd' hdd with hr | hr
      · exact hr hs
      · exact hr hs.symm
theorem bridge_iff (hx : x.Valid) (hA : HasAugPath (M0 x)) (y z : Fin (n0 x)) :
    (dpInst x).IsBridge y z ↔ InEc (G0 x) (M0 x) y z := by
  unfold DPInstance.IsBridge
  rw [mem_bridges, mem_bridges]
  constructor
  · rintro (⟨d, -, h⟩ | ⟨d, -, h⟩)
    · obtain ⟨-, h1, h2⟩ := bridgeOf_some x h
      simp only [Prod.mk.injEq] at h2
      rw [h2.1, h2.2]; exact h1
    · obtain ⟨-, h1, h2⟩ := bridgeOf_some x h
      simp only [Prod.mk.injEq] at h2
      rw [InEc_symm, h2.1, h2.2]; exact h1
  · intro h
    have hadj : (G0 x).Adj y z := by
      have := h.1.1
      rw [SimpleGraph.mem_edgeSet] at this
      exact this
    obtain ⟨d, hd, he⟩ := (G0_adj_iff x hx y z).1 hadj
    have hbr : ∀ d : Fin (n0 x) × Fin (n0 x) × Bool, InEc (G0 x) (M0 x) d.1 d.2.1 →
        bridgeOf x d = some (d.1, d.2.1) := by
      intro d hd
      unfold bridgeOf
      rw [if_pos ⟨hA, hd⟩]
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨d, hd, ?_⟩
      rw [hbr d (by rw [h1, h2]; exact h), h1, h2]
    · right; refine ⟨d, hd, ?_⟩
      rw [hbr d (by rw [h1, h2, InEc_symm]; exact h), h1, h2]
theorem dpIff' (hx : x.Valid) (hA : HasAugPath (M0 x)) (d) :
    (dpInst x).IsDoublePath d ↔ IsDoublePathABD (G0 x) (M0 x) (InEc (G0 x) (M0 x)) d := by
  unfold DPInstance.IsDoublePath IsDoublePathABD DPInstance.IsPathToU IsH0PathToU
  simp only [bridge_iff x hx hA, arc_eq x hx, mem_sinkSet]
theorem filterMap_len_add {α β : Type} (f g : α → Option β) (l : List α)
    (h : ∀ a ∈ l, f a = none ∨ g a = none) :
    (l.filterMap f).length + (l.filterMap g).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a (List.mem_cons_self) with ha | ha
    · rw [List.filterMap_cons_none ha]
      cases hg : g a with
      | none => rw [List.filterMap_cons_none hg]; simp; omega
      | some b => rw [List.filterMap_cons_some hg]; simp; omega
    · rw [List.filterMap_cons_none (f := g) ha]
      cases hf : f a with
      | none => rw [List.filterMap_cons_none hf]; simp; omega
      | some b => rw [List.filterMap_cons_some hf]; simp; omega
theorem sizes' (_hx : x.Valid) :
    (dpInst x).arcs.length + (dpInst x).bridges.length ≤ x.edges.length ∧ n0 x ≤ n ∧
      n0 x ≤ 2 * x.edges.length := by
  refine ⟨?_, n0_le_n x, n0_le_2m x⟩
  rw [← x0_length]
  apply filterMap_len_add
  intro d _
  cases ha : arcOf x d with
  | none => exact Or.inl rfl
  | some p =>
    right
    obtain ⟨h1, h2⟩ := arcOf_some x ha
    unfold bridgeOf
    rw [if_neg]
    rintro ⟨-, hc⟩
    refine hc.1.2 ⟨_, _, h1, ?_⟩
    have := congrArg (Sym2.map ExtV.orig) h2
    simpa using this.symm
end dp
end ForgetAlt.FA.MG1
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG1
open ForgetAlt BergeMatching.Core
theorem extRep : M_extRep := fun x hx => extRep' x hx
theorem hasAug : M_hasAug := fun _ _ hM => hasAug' hM
theorem freeDist : M_freeDist := fun _ _ _ u hu => freeDist' u hu
theorem dpValid : M_dpValid := fun x hx => dpValid' x hx
theorem dpIff : M_dpIff := fun x hx hA d => dpIff' x hx hA d
theorem sizes : M_sizes := fun x hx => sizes' x hx
theorem noAug : M_noAug := fun G M h => noAug' G M h
theorem encDP : M_encDP := fun I D hD => encDP' I D hD
theorem sapSum : M_sapSum := fun M A hA => sapSum' M A hA
end ForgetAlt.FA.MG1
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.FIN
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
section matching
variable {n : ℕ}
theorem rl_inj (x : AugInstance n) {p q : Fin n} (hp : p ∈ vertsOf x) (_hq : q ∈ vertsOf x)
    (h : rl x p = rl x q) : p = q := by
  unfold rl at h
  exact (List.idxOf_inj hp).mp h
theorem M0_adj (x : AugInstance n) (v w : Fin (n0 x)) (h : (M0 x).Adj v w) :
    ∃ e0 ∈ x.edges, e0.2.2 = true ∧
      ((rl x e0.1 = v ∧ rl x e0.2.1 = w) ∨ (rl x e0.1 = w ∧ rl x e0.2.1 = v)) := by
  change (x0 x).matchGraph.Adj v w at h
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, ⟨e, he, hf, h1, h2⟩ | ⟨e, he, hf, h1, h2⟩⟩ := h
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inl ⟨by rw [← h1], by rw [← h2]⟩⟩
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inr ⟨by rw [← h1], by rw [← h2]⟩⟩
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  have : Std.Symm R := ⟨hs⟩
  exact h.forall ha hb hab
theorem M0_isMatching (x : AugInstance n) (hx : x.Valid) : (M0 x).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have hvw : v ≠ w := (M0 x).adj_sub hw |>.ne
  have hvw' : v ≠ w' := (M0 x).adj_sub hw' |>.ne
  obtain ⟨e, he, hf, he'⟩ := M0_adj x v w hw
  obtain ⟨e', he2, hf', he2'⟩ := M0_adj x v w' hw'
  have hV := fun (y : Fin n × Fin n × Bool) (hy : y ∈ x.edges) => mem_vertsOf_of_edge (x := x) hy
  by_cases hee : e = e'
  · subst hee
    apply Fin.ext
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h4, ← h2]
    · exfalso; apply hvw'; apply Fin.ext; rw [← h1, ← h3]
    · exfalso; apply hvw; apply Fin.ext; rw [← h1, ← h3]
    · rw [← h3, ← h1]
  · exfalso
    have hF := hx.2.2
    have hme : e ∈ x.edges.filter (fun e => e.2.2) := by simp [he, hf]
    have hme' : e' ∈ x.edges.filter (fun e => e.2.2) := by simp [he2, hf']
    have hR := pw_forall (by
      intro a b ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩) hF hme hme' hee
    obtain ⟨r1, r2, r3, r4⟩ := hR
    have hv1 := hV e he
    have hv2 := hV e' he2
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact r1 (rl_inj x hv1.1 hv2.1 (by rw [h1, h3]))
    · exact r2 (rl_inj x hv1.1 hv2.2 (by rw [h1, h4]))
    · exact r3 (rl_inj x hv1.2 hv2.1 (by rw [h2, h3]))
    · exact r4 (rl_inj x hv1.2 hv2.2 (by rw [h2, h4]))
end matching
section chain
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem adj_f_aux {u : V} (hu : IsNeutral M u) : (extGraph G M).Adj .f (.aux u) := hu
theorem adj_aux_orig {u : V} (hu : IsNeutral M u) : (extGraph G M).Adj (.aux u) (.orig u) :=
  ⟨rfl, hu⟩
theorem aux_orig_mem {u : V} (hu : IsNeutral M u) : s(ExtV.aux u, ExtV.orig u) ∈ extMatching G M :=
  Or.inr ⟨u, hu, rfl⟩
def pAux {u : V} (hu : IsNeutral M u) : (extGraph G M).Walk .f (.aux u) :=
  Walk.cons (adj_f_aux hu) Walk.nil
def pOrig {u : V} (hu : IsNeutral M u) : (extGraph G M).Walk .f (.orig u) :=
  Walk.cons (adj_f_aux hu) (Walk.cons (adj_aux_orig hu) Walk.nil)
theorem AP_pAux {u : V} (hu : IsNeutral M u) : AP (pAux hu) := by
  refine ⟨?_, ?_⟩
  · simp [pAux, Walk.isPath_def]
  · exact ⟨by simp [f_edge_not_mem], trivial⟩
theorem AP_pOrig {u : V} (hu : IsNeutral M u) : AP (pOrig hu) := by
  refine ⟨?_, ?_⟩
  · simp [pOrig, Walk.isPath_def]
  · exact ⟨by simp [f_edge_not_mem], by simp [aux_orig_mem hu], trivial⟩
theorem reach_aux {u : V} (hu : IsNeutral M u) : Reach G M (.aux u) :=
  lt_of_le_of_lt (distA_le_length _ (AP_pAux hu)) (ENat.natCast_lt_top _)
theorem reach_orig {u : V} (hu : IsNeutral M u) : Reach G M (.orig u) :=
  lt_of_le_of_lt (distA_le_length _ (AP_pOrig hu)) (ENat.natCast_lt_top _)
theorem candParents_orig_free {u : V} (hu : IsNeutral M u) {p : ExtV V}
    (hp : p ∈ candParents G M (.orig u)) : p = .aux u := by
  obtain ⟨q, h, -, -, hlen⟩ := hp
  have h2 : distA G M (.orig u) ≤ 2 := by
    have := distA_le_length _ (AP_pOrig hu); simpa [pOrig] using this
  rw [← hlen] at h2
  have hl : q.length ≤ 1 := by
    rw [Walk.length_concat] at h2
    have : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by exact_mod_cast h2
    have := ENat.natCast_le_natCast.1 this
    omega
  cases q with
  | nil => exact absurd h (by simp [extGraph, extAdj])
  | cons h1 q' =>
    cases q' with
    | nil =>
      cases p with
      | f => exact absurd h1 (by simp [extGraph, extAdj])
      | orig a => exact absurd h1 (by simp [extGraph, extAdj])
      | aux a =>
        have : a = u := h.1
        rw [this]
    | cons h2 q'' => simp at hl
theorem candParents_aux_free {u : V} (hu : IsNeutral M u) {p : ExtV V}
    (hp : p ∈ candParents G M (.aux u)) : p = .f := by
  obtain ⟨q, h, -, -, hlen⟩ := hp
  have h2 : distA G M (.aux u) ≤ 1 := by
    have := distA_le_length _ (AP_pAux hu); simpa [pAux] using this
  rw [← hlen] at h2
  cases q with
  | nil => rfl
  | cons h1 q' =>
    rw [Walk.length_concat, Walk.length_cons] at h2
    exact absurd h2 (by
      intro hc
      have : ((q'.length + 1 + 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by exact_mod_cast hc
      have := ENat.natCast_le_natCast.1 this
      omega)
theorem not_free_of_h0Adj {a b : V} (h : h0Adj G M a b) : ¬ IsNeutral M a := by
  intro ha
  have := candParents_orig_free ha h.2
  cases this
theorem iterate_parT_f (par : ExtV V → ExtV V) (j : ℕ) : (parT par)^[j] .f = .f :=
  Function.iterate_fixed rfl j
theorem chain_root (par : ExtV V → ExtV V) (hT : IsABT G M par) (s : V) (hs : IsNeutral M s) :
    ∀ (P : List V) (y : V), (y :: P).IsChain (h0Adj G M) →
      RespectsPath par ((y :: P).map .orig) → (y :: P).getLast? = some s →
      Reach G M (.orig y) ∧ (∃ k, (parT par)^[k] (.orig y) = .orig s) ∧
        ∀ j (u : V), IsNeutral M u → (parT par)^[j] (.orig y) = .orig u → u = s := by
  intro P
  induction P with
  | nil =>
    intro y _ _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨reach_orig hs, ⟨0, rfl⟩, ?_⟩
    intro j u hu hj
    have hpar : par (.orig y) = .aux y :=
      candParents_orig_free hs (hT _ (by simp) (reach_orig hs))
    have hpa : par (.aux y) = .f :=
      candParents_aux_free hs (hT _ (by simp) (reach_aux hs))
    rcases j with _ | _ | j
    · simpa using hj.symm
    · simp [parT, hpar] at hj
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hj
      change (parT par)^[j] (parT par (par (.orig y))) = _ at hj
      rw [hpar] at hj
      change (parT par)^[j] (par (.aux y)) = _ at hj
      rw [hpa, iterate_parT_f] at hj
      cases hj
  | cons b rest ih =>
    intro y hc hr hl
    rw [List.isChain_cons_cons] at hc
    simp only [List.map_cons, RespectsPath, List.isChain_cons_cons] at hr
    have hl' : (b :: rest).getLast? = some s := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    obtain ⟨-, ⟨k, hk⟩, huniq⟩ := ih b hc.2 hr.2 hl'
    refine ⟨hc.1.1, ⟨k + 1, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply]
      change (parT par)^[k] (par (.orig y)) = _
      rw [hr.1]; exact hk
    · intro j u hu hj
      rcases j with _ | j
      · simp only [Function.iterate_zero, id_eq, ExtV.orig.injEq] at hj
        subst hj
        exact absurd hu (not_free_of_h0Adj hc.1)
      · rw [Function.iterate_succ_apply] at hj
        change (parT par)^[j] (par (.orig y)) = _ at hj
        rw [hr.1] at hj
        exact huniq j u hu hj
theorem chain_of_H0 (par : ExtV V → ExtV V) (hT : IsABT G M par) {y : V} {P : List V} {s : V}
    (hP : IsH0PathToU G M y P) (hR : RespectsPath par (P.map .orig)) (hl : P.getLast? = some s) :
    IsNeutral M s ∧ s ∈ P ∧ InSubtree G M par (.orig s) (.orig y) ∧
      ∀ j (u : V), IsNeutral M u → (parT par)^[j] (.orig y) = .orig u → u = s := by
  obtain ⟨⟨hne, -, hch⟩, hhd, u, hu, hfree⟩ := hP
  rw [hl] at hu; cases hu
  have hsP : s ∈ P := List.mem_of_getLast? hl
  cases P with
  | nil => simp at hne
  | cons y' P =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    obtain ⟨hreach, hk, huniq⟩ := chain_root par hT s hfree P y' hch hR hl
    exact ⟨hfree, hsP, ⟨hreach, hk⟩, huniq⟩
end chain
end ForgetAlt.FA.FIN
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG2
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
def M_pcMirrorFix : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ (par : ExtV V → ExtV V) (mie : ExtV V → Sym2 (ExtV V)) (ori : ExtV V → ExtV V × ExtV V),
      IsABT G M par → MIEChoice G M par mie →
      (∀ t, (∃ e, IsIncoming G M par t e) → mie t = s((ori t).1, (ori t).2) ∧
        ¬ InSubtree G M par t (ori t).1 ∧ InSubtree G M par t (ori t).2) →
      ∀ (s t : ExtV V) (θ : Parity) (y z : ExtV V), θ ≠ alpha G M t →
        ¬ InSubtree G M par t y → InSubtree G M par t z → vlevelE G M s(y, z) < ⊤ →
        ∀ (fuel : ℕ) (L : List (ExtV V)), ExtV.f ∉ L →
          (pathConstruction G M par mie fuel s t θ s(y, z) = some L ↔
            pcG G M par ori fuel s t θ (y, z) = some L)
def comb {X : Type} : Option (List X) → Option (List X) → Option (List X)
  | some Y, some Z => some (Y ++ Z.reverse)
  | _, _ => none
theorem comb_eq_some {X : Type} (a b : Option (List X)) (L : List X) :
    comb a b = some L ↔ ∃ Y Z, a = some Y ∧ b = some Z ∧ Y ++ Z.reverse = L := by
  cases a <;> cases b <;> simp [comb]
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem pc_succ_line6 (par : ExtV V → ExtV V) (mie : ExtV V → Sym2 (ExtV V)) (fuel : ℕ)
    (s t : ExtV V) (θ : Parity) (e : Sym2 (ExtV V)) (hst : s ≠ t) (hθ : θ ≠ alpha G M t) :
    pathConstruction G M par mie (fuel + 1) s t θ e =
      comb (pathConstruction G M par mie fuel s (splitInc G M par t e).1 (rho G M e)
          (mie (splitInc G M par t e).1))
        (pathConstruction G M par mie fuel t (splitInc G M par t e).2 (rho G M e)
          (mie (splitInc G M par t e).2)) := by
  rw [pathConstruction, if_neg hst, if_neg hθ]
  dsimp only
  generalize pathConstruction G M par mie fuel s (splitInc G M par t e).1 (rho G M e)
    (mie (splitInc G M par t e).1) = a
  generalize pathConstruction G M par mie fuel t (splitInc G M par t e).2 (rho G M e)
    (mie (splitInc G M par t e).2) = b
  cases a <;> cases b <;> rfl
theorem pcG_succ_line6 (par : ExtV V → ExtV V) (ori : ExtV V → ExtV V × ExtV V) (fuel : ℕ)
    (s t : ExtV V) (θ : Parity) (yz : ExtV V × ExtV V) (hst : s ≠ t) (hθ : θ ≠ alpha G M t) :
    pcG G M par ori (fuel + 1) s t θ yz =
      comb (pcG G M par ori fuel s yz.1 (rho G M s(yz.1, yz.2)) (ori yz.1))
        (pcG G M par ori fuel t yz.2 (rho G M s(yz.1, yz.2)) (ori yz.2)) := by
  rw [pcG, if_neg hst, if_neg hθ]
  generalize pcG G M par ori fuel s yz.1 (rho G M s(yz.1, yz.2)) (ori yz.1) = a
  generalize pcG G M par ori fuel t yz.2 (rho G M s(yz.1, yz.2)) (ori yz.2) = b
  cases a <;> cases b <;> rfl
theorem splitInc_eq (par : ExtV V → ExtV V) (t y z : ExtV V) (hy : ¬ InSubtree G M par t y)
    (hz : InSubtree G M par t z) : splitInc G M par t s(y, z) = (y, z) := by
  unfold splitInc
  have hex : ∃ yz : ExtV V × ExtV V, s(y, z) = s(yz.1, yz.2) ∧ ¬ InSubtree G M par t yz.1 ∧
      InSubtree G M par t yz.2 := ⟨(y, z), rfl, hy, hz⟩
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  generalize hex.choose = w at h1 h2 h3 ⊢
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hz h2
def Good (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V) (t : ExtV V) (θ : Parity)
    (e : Sym2 (ExtV V)) (yz : ExtV V × ExtV V) : Prop :=
  (θ = alpha G M t → dist G M θ t < ⊤) ∧
  (θ ≠ alpha G M t → e = s(yz.1, yz.2) ∧ ¬ InSubtree G M par t yz.1 ∧
    InSubtree G M par t yz.2 ∧ vlevelE G M e < ⊤)
theorem candParent_dist {t p : ExtV V} (hp : p ∈ candParents G M t) :
    dist G M (alpha G M t).flip p < ⊤ := by
  obtain ⟨q, h, hq, hpar, -⟩ := hp
  rw [isAltPath_iff_AP, AP_concat_iff] at hq
  rw [Walk.length_concat, parityOf_succ] at hpar
  have : parityOf q.length = (alpha G M t).flip := by rw [← hpar, IKYA.flip_flip]
  exact lt_of_le_of_lt (dist_le q hq.1 this) (ENat.natCast_lt_top _)
variable [Finite V]
theorem exists_incoming (hM : M.IsMatching) {par : ExtV V → ExtV V} (hT : IsABT G M par)
    {t : ExtV V} {θ : Parity} (hd : dist G M θ t < ⊤) (hθ : θ ≠ alpha G M t) :
    ∃ e, IsIncoming G M par t e ∧ vlevelE G M e < ⊤ := by
  have hβ : θ = beta G M t := parity_eq_or _ _ (Ne.symm hθ)
  have hB : distB G M t < ⊤ := by rw [← dist_beta, ← hβ]; exact hd
  have hA : distA G M t < ⊤ := lt_of_le_of_lt (distA_le_dist θ t) hd
  have hV : vlevelV G M t < ⊤ := by unfold vlevelV; exact ENat.add_lt_top.2 ⟨hA, hB⟩
  rw [(lemma_3_8 G M hM par hT).1 t hA] at hV
  obtain ⟨e, hV⟩ := iInf_lt_iff.1 hV
  obtain ⟨he, hV⟩ := iInf_lt_iff.1 hV
  exact ⟨e, he, hV⟩
section
variable (hM : M.IsMatching) {par : ExtV V → ExtV V} {mie : ExtV V → Sym2 (ExtV V)}
  {ori : ExtV V → ExtV V × ExtV V} (hT : IsABT G M par) (hmie : MIEChoice G M par mie)
  (hori : ∀ t, (∃ e, IsIncoming G M par t e) → mie t = s((ori t).1, (ori t).2) ∧
        ¬ InSubtree G M par t (ori t).1 ∧ InSubtree G M par t (ori t).2)
include hM hT hmie hori
theorem good_of_dist {t : ExtV V} {θ : Parity} (hd : dist G M θ t < ⊤) :
    Good G M par t θ (mie t) (ori t) := by
  refine ⟨fun _ => hd, fun hθ => ?_⟩
  obtain ⟨e, he, hv⟩ := exists_incoming hM hT hd hθ
  obtain ⟨h1, h2, h3⟩ := hori t ⟨e, he⟩
  refine ⟨h1, h2, h3, ?_⟩
  have hle := (hmie t ⟨e, he⟩).2 e he
  by_contra hc
  have htop : vlevelE G M (mie t) = ⊤ := top_unique (not_lt.1 hc)
  rw [level_of_top htop, level_of_ne_top hv.ne] at hle
  exact absurd hle (by simp)
theorem pc_iff (fuel : ℕ) : ∀ (s t : ExtV V) (θ : Parity) (e : Sym2 (ExtV V))
    (yz : ExtV V × ExtV V), Good G M par t θ e yz → ∀ L : List (ExtV V), ExtV.f ∉ L →
      (pathConstruction G M par mie fuel s t θ e = some L ↔ pcG G M par ori fuel s t θ yz = some L) := by
  induction fuel with
  | zero => intro s t θ e yz _ L _; simp [pathConstruction, pcG]
  | succ fuel ih =>
    intro s t θ e yz hg L hL
    by_cases hst : s = t
    · rw [pathConstruction, pcG, if_pos hst, if_pos hst]
    by_cases hθ : θ = alpha G M t
    · rw [pathConstruction, pcG, if_neg hst, if_neg hst, if_pos hθ, if_pos hθ,
        Option.map_eq_some_iff, Option.map_eq_some_iff]
      have hd := hg.1 hθ
      have hgood : t ≠ .f → Good G M par (par t) θ.flip (mie (par t)) (ori (par t)) := by
        intro ht
        apply good_of_dist hM hT hmie hori
        have hreach : Reach G M t := lt_of_le_of_lt (distA_le_dist θ t) hd
        have := candParent_dist (hT t ht hreach)
        rw [hθ]; exact this
      constructor
      · rintro ⟨L', h1, rfl⟩
        have ht : t ≠ .f := by rintro rfl; exact hL (by simp)
        have hL' : ExtV.f ∉ L' := fun h => hL (List.mem_append_left _ h)
        exact ⟨L', (ih _ _ _ _ _ (hgood ht) L' hL').1 h1, rfl⟩
      · rintro ⟨L', h1, rfl⟩
        have ht : t ≠ .f := by rintro rfl; exact hL (by simp)
        have hL' : ExtV.f ∉ L' := fun h => hL (List.mem_append_left _ h)
        exact ⟨L', (ih _ _ _ _ _ (hgood ht) L' hL').2 h1, rfl⟩
    · obtain ⟨he, hy, hz, hv⟩ := hg.2 hθ
      subst he
      rw [pc_succ_line6 par mie fuel s t θ _ hst hθ, pcG_succ_line6 par ori fuel s t θ yz hst hθ,
        splitInc_eq par t yz.1 yz.2 hy hz, comb_eq_some, comb_eq_some]
      rw [vlevelE_mk] at hv
      have hv1 : dist G M (rho G M s(yz.1, yz.2)) yz.1 < ⊤ := by
        simp only [ENat.add_lt_top] at hv; exact hv.1.1
      have hv2 : dist G M (rho G M s(yz.1, yz.2)) yz.2 < ⊤ := by
        simp only [ENat.add_lt_top] at hv; exact hv.1.2
      have g1 := good_of_dist hM hT hmie hori hv1
      have g2 := good_of_dist hM hT hmie hori hv2
      constructor
      · rintro ⟨Y, Z, h1, h2, rfl⟩
        have hY : ExtV.f ∉ Y := fun h => hL (List.mem_append_left _ h)
        have hZ : ExtV.f ∉ Z := fun h => hL (List.mem_append_right _ (List.mem_reverse.2 h))
        exact ⟨Y, Z, (ih _ _ _ _ _ g1 Y hY).1 h1, (ih _ _ _ _ _ g2 Z hZ).1 h2, rfl⟩
      · rintro ⟨Y, Z, h1, h2, rfl⟩
        have hY : ExtV.f ∉ Y := fun h => hL (List.mem_append_left _ h)
        have hZ : ExtV.f ∉ Z := fun h => hL (List.mem_append_right _ (List.mem_reverse.2 h))
        exact ⟨Y, Z, (ih _ _ _ _ _ g1 Y hY).2 h1, (ih _ _ _ _ _ g2 Z hZ).2 h2, rfl⟩
end
end ForgetAlt.FA.MG2
theorem ForgetAlt.FA.MG2.pcMirrorFix : ForgetAlt.FA.MG2.M_pcMirrorFix := by
  intro V _ G M hM par mie ori hT hmie hori s t θ y z hθ hy hz hv fuel L hL
  exact ForgetAlt.FA.MG2.pc_iff hM hT hmie hori fuel s t θ s(y, z) (y, z)
    ⟨fun h => absurd h hθ, fun _ => ⟨rfl, hy, hz, hv⟩⟩ L hL
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG2
open ForgetAlt BergeMatching.Core SimpleGraph ForgetAlt.IKYA
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem adj_f_aux {u : V} (hu : IsNeutral M u) : (extGraph G M).Adj .f (.aux u) := hu
theorem adj_aux_orig {u : V} (hu : IsNeutral M u) : (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
theorem aux_orig_mem {u : V} (hu : IsNeutral M u) : s(ExtV.aux u, ExtV.orig u) ∈ extMatching G M :=
  Or.inr ⟨u, hu, rfl⟩
def pAux {u : V} (hu : IsNeutral M u) : (extGraph G M).Walk .f (.aux u) :=
  Walk.cons (adj_f_aux hu) Walk.nil
def pOrig {u : V} (hu : IsNeutral M u) : (extGraph G M).Walk .f (.orig u) :=
  Walk.cons (adj_f_aux hu) (Walk.cons (adj_aux_orig hu) Walk.nil)
theorem AP_pAux {u : V} (hu : IsNeutral M u) : AP (pAux hu) := by
  refine ⟨?_, ?_⟩
  · simp [pAux, Walk.isPath_def]
  · exact ⟨by simp [f_edge_not_mem], trivial⟩
theorem AP_pOrig {u : V} (hu : IsNeutral M u) : AP (pOrig hu) := by
  refine ⟨?_, ?_⟩
  · simp [pOrig, Walk.isPath_def]
  · exact ⟨by simp [f_edge_not_mem], by simp [aux_orig_mem hu], trivial⟩
theorem reach_aux {u : V} (hu : IsNeutral M u) : Reach G M (.aux u) :=
  lt_of_le_of_lt (distA_le_length _ (AP_pAux hu)) (ENat.natCast_lt_top _)
theorem reach_orig {u : V} (hu : IsNeutral M u) : Reach G M (.orig u) :=
  lt_of_le_of_lt (distA_le_length _ (AP_pOrig hu)) (ENat.natCast_lt_top _)
theorem candParents_orig_free {u : V} (hu : IsNeutral M u) {p : ExtV V}
    (hp : p ∈ candParents G M (.orig u)) : p = .aux u := by
  obtain ⟨q, h, -, -, hlen⟩ := hp
  have h2 : distA G M (.orig u) ≤ 2 := by
    have := distA_le_length _ (AP_pOrig hu); simpa [pOrig] using this
  rw [← hlen] at h2
  have hl : q.length ≤ 1 := by
    rw [Walk.length_concat] at h2
    have : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by exact_mod_cast h2
    have := ENat.natCast_le_natCast.1 this
    omega
  cases q with
  | nil => exact absurd h (by simp [extGraph, extAdj])
  | cons h1 q' =>
    cases q' with
    | nil =>
      cases p with
      | f => exact absurd h1 (by simp [extGraph, extAdj])
      | orig a => exact absurd h1 (by simp [extGraph, extAdj])
      | aux a =>
        have : a = u := h.1
        rw [this]
    | cons h2 q'' => simp at hl
theorem candParents_aux_free {u : V} (hu : IsNeutral M u) {p : ExtV V}
    (hp : p ∈ candParents G M (.aux u)) : p = .f := by
  obtain ⟨q, h, -, -, hlen⟩ := hp
  have h2 : distA G M (.aux u) ≤ 1 := by
    have := distA_le_length _ (AP_pAux hu); simpa [pAux] using this
  rw [← hlen] at h2
  cases q with
  | nil => rfl
  | cons h1 q' =>
    rw [Walk.length_concat, Walk.length_cons] at h2
    exact absurd h2 (by
      intro hc
      have : ((q'.length + 1 + 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by exact_mod_cast hc
      have := ENat.natCast_le_natCast.1 this
      omega)
theorem not_free_of_h0Adj {a b : V} (h : h0Adj G M a b) : ¬ IsNeutral M a := by
  intro ha
  have := candParents_orig_free ha h.2
  cases this
theorem iterate_parT_f (par : ExtV V → ExtV V) (j : ℕ) : (parT par)^[j] .f = .f :=
  Function.iterate_fixed rfl j
theorem chain_root (par : ExtV V → ExtV V) (hT : IsABT G M par) (s : V) (hs : IsNeutral M s) :
    ∀ (P : List V) (y : V), (y :: P).IsChain (h0Adj G M) →
      RespectsPath par ((y :: P).map .orig) → (y :: P).getLast? = some s →
      Reach G M (.orig y) ∧ (∃ k, (parT par)^[k] (.orig y) = .orig s) ∧
        ∀ j (u : V), IsNeutral M u → (parT par)^[j] (.orig y) = .orig u → u = s := by
  intro P
  induction P with
  | nil =>
    intro y _ _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨reach_orig hs, ⟨0, rfl⟩, ?_⟩
    intro j u hu hj
    have hpar : par (.orig y) = .aux y :=
      candParents_orig_free hs (hT _ (by simp) (reach_orig hs))
    have hpa : par (.aux y) = .f :=
      candParents_aux_free hs (hT _ (by simp) (reach_aux hs))
    rcases j with _ | _ | j
    · simpa using hj.symm
    · simp [parT, hpar] at hj
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hj
      change (parT par)^[j] (parT par (par (.orig y))) = _ at hj
      rw [hpar] at hj
      change (parT par)^[j] (par (.aux y)) = _ at hj
      rw [hpa, iterate_parT_f] at hj
      cases hj
  | cons b rest ih =>
    intro y hc hr hl
    rw [List.isChain_cons_cons] at hc
    simp only [List.map_cons, RespectsPath, List.isChain_cons_cons] at hr
    have hl' : (b :: rest).getLast? = some s := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    obtain ⟨-, ⟨k, hk⟩, huniq⟩ := ih b hc.2 hr.2 hl'
    refine ⟨hc.1.1, ⟨k + 1, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply]
      change (parT par)^[k] (par (.orig y)) = _
      rw [hr.1]; exact hk
    · intro j u hu hj
      rcases j with _ | j
      · simp only [Function.iterate_zero, id_eq, ExtV.orig.injEq] at hj
        subst hj
        exact absurd hu (not_free_of_h0Adj hc.1)
      · rw [Function.iterate_succ_apply] at hj
        change (parT par)^[j] (par (.orig y)) = _ at hj
        rw [hr.1] at hj
        exact huniq j u hu hj
theorem rootFreeOk : M_rootFree := by
  intro V _ G M _ B par hT y P s hP hR hl
  obtain ⟨⟨hne, -, hch⟩, hhd, u, hu, hfree⟩ := hP
  rw [hl] at hu; cases hu
  cases P with
  | nil => simp at hne
  | cons y' P =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    obtain ⟨hreach, hk, huniq⟩ := chain_root par hT s hfree P y' hch hR hl
    have hex : ∃ u : V, IsNeutral M u ∧ InSubtree G M par (.orig u) (.orig y') :=
      ⟨s, hfree, hreach, hk⟩
    unfold rootFree
    rw [dif_pos hex]
    obtain ⟨h1, -, j, hj⟩ := hex.choose_spec
    rw [huniq j _ h1 hj]
end ForgetAlt.FA.MG2
end


