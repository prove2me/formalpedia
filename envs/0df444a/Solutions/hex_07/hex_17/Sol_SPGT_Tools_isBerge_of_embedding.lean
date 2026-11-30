-- Prove2me | solution 1 for SPGT.Tools.isBerge_of_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:26.3598+00:00
-- url     : https://prove2.me/submissions/2f2d6d9a-2b97-4108-92cb-9f64483f09e5

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main SPGT

namespace TOOLSAux


theorem isInducedPath_reverse {V : Type*} (G : SimpleGraph V) (P : List V) :
    IsInducedPath G P.reverse ↔ IsInducedPath G P := by
  suffices h : ∀ P : List V, IsInducedPath G P → IsInducedPath G P.reverse by
    exact ⟨fun h' => by simpa using h _ h', h P⟩
  intro P ⟨hne, hnd, hadj⟩
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem succ_mod_iff {x y n : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rcases Nat.lt_or_ge (x + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show x + 1 = n by omega, Nat.mod_self]; omega

theorem isHole_reverse {V : Type*} (G : SimpleGraph V) (c : List V) (h : IsHole G c) :
    IsHole G c.reverse := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨c.length - 1 - i, by omega⟩ ⟨c.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this, succ_mod_iff (by omega) (by omega), succ_mod_iff (by omega) (by omega),
    succ_mod_iff hi hj, succ_mod_iff hj hi]
  omega

theorem succ_mod_ite {x n : ℕ} (hx : x < n) :
    (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem succ_mod_spec {x n : ℕ} (hx : x < n) :
    (x + 1 = n ∧ (x + 1) % n = 0) ∨ (x + 1 < n ∧ (x + 1) % n = x + 1) := by
  rcases Nat.lt_or_ge (x + 1) n with h | h
  · exact Or.inr ⟨h, Nat.mod_eq_of_lt h⟩
  · exact Or.inl ⟨by omega, by rw [show x + 1 = n by omega, Nat.mod_self]⟩

theorem rot_key (a b n : ℕ) (ha : a < n) (hb : b < n) :
    (((a + 1) % n + 1) % n = (b + 1) % n ∨ ((b + 1) % n + 1) % n = (a + 1) % n) ↔
      ((a + 1) % n = b ∨ (b + 1) % n = a) := by
  have s1 := succ_mod_spec ha
  have s2 := succ_mod_spec hb
  have l1 := Nat.mod_lt (a + 1) (show 0 < n by omega)
  have l2 := Nat.mod_lt (b + 1) (show 0 < n by omega)
  generalize (a + 1) % n = A at *
  generalize (b + 1) % n = B at *
  have s3 := succ_mod_spec l1
  have s4 := succ_mod_spec l2
  generalize (A + 1) % n = A' at *
  generalize (B + 1) % n = B' at *
  omega

theorem isHole_rotate_one {V : Type*} (G : SimpleGraph V) (c : List V) (h : IsHole G c) :
    IsHole G (c.rotate 1) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hn : 0 < c.length := by omega
  refine ⟨by simpa using h4, List.nodup_rotate.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_rotate] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_rotate]
  have := hadj ⟨(i + 1) % c.length, Nat.mod_lt _ hn⟩ ⟨(j + 1) % c.length, Nat.mod_lt _ hn⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  exact rot_key _ _ _ hi hj

theorem isHole_rotate {V : Type*} (G : SimpleGraph V) (c : List V) (k : ℕ) (h : IsHole G c) :
    IsHole G (c.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact isHole_rotate_one G _ ih


theorem hole_map {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f) (hadj : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y) (L : List V)
    (h : IsHole H L) : IsHole G (L.map f) := by
  obtain ⟨h4, hnd, ha⟩ := h
  refine ⟨by simpa using h4, hnd.map hf, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_map] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_map, hadj]
  exact ha ⟨i, hi⟩ ⟨j, hj⟩

theorem isBerge_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsBerge Gᶜ ↔ IsBerge G := by
  unfold IsBerge; rw [compl_compl]; exact And.comm

theorem isBerge_of_embedding {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {W : Type*}
    (H : SimpleGraph W) (f : H ↪g G) (hG : IsBerge G) : IsBerge H := by
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · have := hG.1 _ (hole_map H G f f.injective (fun x y => f.map_adj_iff) L hL)
    simpa using this
  · have := hG.2 _ (hole_map Hᶜ Gᶜ f f.injective (fun x y => by
      simp only [SimpleGraph.compl_adj, f.map_adj_iff, ne_eq, f.injective.eq_iff]) L hL)
    simpa using this

theorem mjoin_compl_imp {V : Type*} (G : SimpleGraph V) : IsMJoin G → IsMJoin Gᶜ := by
  rintro ⟨A, B, hA, hB, hAB, hA1, hB1, hout, ⟨v1, a1, b1, c1, d1⟩, ⟨v2, a2, b2, c2, d2⟩,
    ⟨v3, a3, b3, c3, d3⟩, ⟨v4, a4, b4, c4, d4⟩⟩
  have neAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => hAB.ne_of_mem ha hb h
  have cc : ∀ v (X : Set V), v ∉ X → (IsCompleteTo Gᶜ v X ↔ IsAnticompleteTo G v X) := by
    intro v X hv
    exact ⟨fun h x hx => by have := h x hx; rw [SimpleGraph.compl_adj] at this; exact this.2,
      fun h x hx => by rw [SimpleGraph.compl_adj]; exact ⟨fun e => hv (e ▸ hx), h x hx⟩⟩
  have ac : ∀ v (X : Set V), v ∉ X → (IsAnticompleteTo Gᶜ v X ↔ IsCompleteTo G v X) := by
    intro v X hv
    exact ⟨fun h x hx => by
      have := h x hx; rw [SimpleGraph.compl_adj] at this; push Not at this
      exact this (fun e => hv (e ▸ hx)),
      fun h x hx => by rw [SimpleGraph.compl_adj]; exact fun h' => h'.2 (h x hx)⟩
  refine ⟨A, B, hA, hB, hAB, fun a ha => ?_, fun b hb => ?_, fun v hvA hvB => ?_,
    ⟨v4, a4, b4, ?_, ?_⟩, ⟨v3, a3, b3, ?_, ?_⟩, ⟨v2, a2, b2, ?_, ?_⟩, ⟨v1, a1, b1, ?_, ?_⟩⟩
  · obtain ⟨⟨b, hb, h1⟩, ⟨b', hb', h2⟩⟩ := hA1 a ha
    refine ⟨⟨b', hb', ?_⟩, ⟨b, hb, ?_⟩⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨neAB a ha b' hb', h2⟩
    · rw [SimpleGraph.compl_adj]; push Not; exact fun _ => h1
  · obtain ⟨⟨a, ha, h1⟩, ⟨a', ha', h2⟩⟩ := hB1 b hb
    refine ⟨⟨a', ha', ?_⟩, ⟨a, ha, ?_⟩⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨(neAB a' ha' b hb).symm, h2⟩
    · rw [SimpleGraph.compl_adj]; push Not; exact fun _ => h1
  · obtain ⟨h1, h2⟩ := hout v hvA hvB
    rw [cc v A hvA, ac v A hvA, cc v B hvB, ac v B hvB]
    exact ⟨h1.symm, h2.symm⟩
  all_goals first
    | (rw [cc _ A ‹_›]; assumption)
    | (rw [ac _ A ‹_›]; assumption)
    | (rw [cc _ B ‹_›]; assumption)
    | (rw [ac _ B ‹_›]; assumption)

theorem mjoin_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsMJoin Gᶜ ↔ IsMJoin G :=
  ⟨fun h => by simpa using mjoin_compl_imp _ h, mjoin_compl_imp G⟩

def ddσ : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | Sum.inl 0 => Sum.inl 2 | Sum.inl 1 => Sum.inl 3 | Sum.inl 2 => Sum.inr 0 | Sum.inl 3 => Sum.inr 1
  | Sum.inr 0 => Sum.inr 3 | Sum.inr 1 => Sum.inr 2 | Sum.inr 2 => Sum.inl 1 | Sum.inr 3 => Sum.inl 0

theorem ddσ_inj : Function.Injective ddσ := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    simp_all [ddσ]

theorem ddσ_adj : ∀ x y, (ddσ x ≠ ddσ y ∧ ¬ DDAdj (ddσ x) (ddσ y)) ↔ DDAdj x y := by
  intro x y
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    simp [ddσ, DDAdj]

theorem doubleDiamond_compl_imp {V : Type*} (G : SimpleGraph V) :
    ContainsDoubleDiamond G → ContainsDoubleDiamond Gᶜ := by
  rintro ⟨f, hf, hadj⟩
  refine ⟨f ∘ ddσ, hf.comp ddσ_inj, fun x y => ?_⟩
  simp only [Function.comp_apply, SimpleGraph.compl_adj, hadj, ne_eq, hf.eq_iff]
  exact ddσ_adj x y

theorem doubleDiamond_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ContainsDoubleDiamond Gᶜ ↔ ContainsDoubleDiamond G :=
  ⟨fun h => by simpa using doubleDiamond_compl_imp _ h, doubleDiamond_compl_imp G⟩


theorem ends_ne {V : Type*} {H : SimpleGraph V} {p : List V} {u v : V} (hp : IsInducedPath H p)
    (hl : 2 ≤ p.length) (hu : p.head? = some u) (hv : p.getLast? = some v) : u ≠ v := by
  intro huv
  subst huv
  rw [List.head?_eq_getElem?] at hu
  rw [List.getLast?_eq_getElem?] at hv
  rw [List.getElem?_eq_getElem (by omega)] at hu hv
  have := hp.2.1.getElem_inj_iff.mp ((Option.some.inj hu).trans (Option.some.inj hv).symm)
  omega

theorem bsp_compl_imp {V : Type*} (G : SimpleGraph V) :
    AdmitsBalancedSkewPartition G → AdmitsBalancedSkewPartition Gᶜ := by
  rintro ⟨A, B, ⟨hd, hu, hA, hB⟩, h1, h2⟩
  refine ⟨B, A, ⟨hd.symm, by rw [Set.union_comm]; exact hu, hB, by rwa [compl_compl]⟩, ?_, ?_⟩
  · intro p u v hp hodd hu' hv' huA hvA hnadj hint
    have hl : 2 ≤ p.length := by
      rcases hodd with ⟨r, hr⟩; omega
    have hne := ends_ne hp hl hu' hv'
    have hadj : G.Adj u v := by
      rw [SimpleGraph.compl_adj] at hnadj; push Not at hnadj; exact hnadj hne
    exact h2 p u v hp hodd hu' hv' huA hvA hadj hint
  · intro p u v hp hodd hu' hv' huB hvB hadj hint
    rw [compl_compl] at hp
    exact h1 p u v hp hodd hu' hv' huB hvB (by rw [SimpleGraph.compl_adj] at hadj; exact hadj.2) hint

theorem bsp_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AdmitsBalancedSkewPartition Gᶜ ↔ AdmitsBalancedSkewPartition G :=
  ⟨fun h => by simpa using bsp_compl_imp _ h, bsp_compl_imp G⟩

end TOOLSAux

open TOOLSAux

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {W : Type*} (H : SimpleGraph W)
    (f : H ↪g G) (hG : IsBerge G) : IsBerge H := by
  exact TOOLSAux.isBerge_of_embedding G H f hG
