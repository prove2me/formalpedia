-- Prove2me | solution 1 for Erdos910.Rudin.Plane.TT_star
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:47:20.402545+00:00
-- url     : https://prove2.me/submissions/6560ed4f-1433-4834-b93e-d1eab314467d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_4b.hex_3c.Thm_Erdos910_Rudin_Plane_strip_heights
import Theorems.hex_88.hex_63.Thm_Erdos910_Rudin_Plane_exists_strip_near
import Theorems.hex_ea.hex_1a.Thm_Erdos910_Rudin_Plane_relOpen_of_region
import Theorems.hex_6e.hex_cf.Thm_Erdos910_Rudin_Plane_mem_TT

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

theorem heights_nonempty : (heights U).Nonempty := by
  obtain ⟨q, hqI, hql⟩ := Q.I_inter_link_nonempty U.k (i := U.i) (by
    show U.i < (stage U.k).L; have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  have hql' : q ∈ U.links := mem_iUnion₂.2 ⟨U.i, ⟨le_rfl, U.i_le_j⟩, hql⟩
  obtain ⟨⟨x, y⟩, hp, -⟩ := (I_inter_links U ▸ ⟨hqI, hql'⟩ :
    q ∈ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U))
  exact ⟨y, hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem phi_inj_U {x y x' y' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) = (stage U.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage U.k).emb.inj (mem_rect_U U hx hy) (mem_rect_U U hx' hy') h
  simpa only [Prod.mk.injEq] using this

variable {U} in
theorem RelOpen.mono_heights {C : Set ℝ} (hC : RelOpen U C) {y : ℝ} (hy : y ∈ C) :
    ∃ ε > 0, heights U ∩ Ioo (y - ε) (y + ε) ⊆ C := by
  obtain ⟨ε, hε, h⟩ := hC.2 y hy
  exact ⟨ε, hε, fun y' hy' => h y' hy'.1 (by rw [abs_lt]; constructor <;> linarith [hy'.2.1, hy'.2.2])⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem pt_mono {n m : ℕ} (hnm : n ≤ m) {i : ℕ} {q : ℝ × ℝ} (h : (f n).pt i = some q) :
    (f m).pt i = some q := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih => exact (hR m).2 i q ih

end final

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR
theorem solution (hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)))
    (hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)))
    {S : Set E} (hS : IsSeparator Q.I S) (hSB : Disjoint S B) {X : Section Q}
    (hX : X.IsStrip U) : ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ TT U r f ∩ S = ∅ := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨K, hKc, hKH, hXK⟩ := strip_heights hX
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := heights_nonempty X
    obtain ⟨xi1, xij, -⟩ := Section.bounds X
    have : (stage X.k).φ (((X.i : ℝ) + (X.j + 1)) / 2, y) ∈ X.carrier := by
      rw [carrier_eq]; exact ⟨_, ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    rw [hXK] at this
    obtain ⟨⟨_, t⟩, ⟨-, ht⟩, -⟩ := this
    exact ⟨t, ht⟩
  have hKrel : RelOpen U K := relOpen_of_region hKH le_rfl (by linarith) le_rfl isOpen_interior
    (by rw [← hXK]; rfl)
  obtain ⟨y, hyK⟩ := hKne
  obtain ⟨ε, hε, hεK⟩ := hKrel.mono_heights hyK
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show y - ε < y by linarith)
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn (show y < y + ε by linarith)
  obtain ⟨m, hm⟩ := hΩ q₁ q₂
  have hOm : Om Ω m = Ioo (q₁ : ℝ) q₂ := by simp only [Om, hm]
  have hOmK : heights U ∩ Om Ω m ⊆ K := fun t ht => by
    rw [hOm] at ht
    exact hεK ⟨ht.1, by linarith [ht.2.1], by linarith [ht.2.2]⟩
  have hne : heights U ∩ Om Ω m ≠ ∅ :=
    nonempty_iff_ne_empty.1 ⟨y, hKH hyK, by rw [hOm]; exact ⟨hq₁', hq₂⟩⟩
  obtain ⟨x₀, y₀, hpt₀, -⟩ := (hTb m 0).resolve_left hne
  obtain ⟨hqB, -, -⟩ := (hI _).ptB m x₀ y₀ hpt₀
  have hqS : (stage U.k).φ (x₀, y₀) ∉ S := fun h => Set.disjoint_left.1 hSB h hqB
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hS.1.isOpen_compl _ hqS
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  obtain ⟨x', y', hpt', Z, hZ, hZne, hZΩ, hdist⟩ := (hTb m k).resolve_left hne
  have hle : 2 * Nat.pair m 0 + 1 + 1 ≤ 2 * Nat.pair m k + 1 + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact le_rfl
    · have := Nat.pair_lt_pair_right m hk0; omega
  have hpt'' := pt_mono hr hI hR hle hpt₀
  rw [hpt'] at hpt''
  simp only [Option.some.injEq, Prod.mk.injEq] at hpt''
  obtain ⟨rfl, rfl⟩ := hpt''
  have hZok := (hI _).ok Z hZ
  obtain ⟨t, htZ⟩ := hZne
  obtain ⟨ε', hε', hε'Z⟩ := hZok.2.2.2.mono_heights htZ
  have htH := hZok.2.2.2.1 htZ
  have htK : t ∈ K := hOmK ⟨htH, hZΩ htZ⟩
  have hxm : ((U.i : ℝ) + (U.j + 1)) / 2 ∈ Ioo (U.i : ℝ) (U.j + 1) :=
    ⟨by linarith, by linarith⟩
  have hp : (stage U.k).φ (((U.i : ℝ) + (U.j + 1)) / 2, t) ∈ X.carrier := by
    rw [hXK]; exact ⟨_, ⟨hxm, htK⟩, rfl⟩
  obtain ⟨Y, hY, hYpts⟩ := exists_strip_near hX hxm htH hp hε'
  refine ⟨Y, hY, eq_empty_iff_forall_notMem.2 fun w hw => ?_⟩
  obtain ⟨⟨hwY, hwT⟩, hwS⟩ := hw
  obtain ⟨x'', hx'', t'', ht''H, ht'', rfl⟩ := hYpts w hwY
  have ht''Z : t'' ∈ Z.C := hε'Z ⟨ht''H, by rw [abs_lt] at ht''; linarith [ht''.1],
    by rw [abs_lt] at ht''; linarith [ht''.2]⟩
  obtain ⟨x, y, he, h1, h2, hyH, hkey⟩ := mem_TT hr hI hR hwT
  have hxy := phi_inj_U U (Ioo_subset_Icc_self hx'') (heights_subset_Icc U ht''H)
    ⟨by linarith, by linarith⟩ (heights_subset_Icc U hyH) he
  obtain ⟨rfl, rfl⟩ := hxy
  have hd := hdist x'' (hkey _ Z hZ ht''Z) t'' ht''Z
  exact hball (show _ ∈ ball _ ρ by rw [mem_ball]; linarith) hwS
