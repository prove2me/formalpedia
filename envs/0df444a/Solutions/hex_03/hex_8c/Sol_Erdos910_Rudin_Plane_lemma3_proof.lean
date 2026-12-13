-- Prove2me | solution 1 for Erdos910.Rudin.Plane.lemma3_proof
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:50:42.630354+00:00
-- url     : https://prove2.me/submissions/ed8ac38d-ceb3-4d69-80f1-498560f1908c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3
import Theorems.hex_ed.hex_0c.Thm_Erdos910_Rudin_isSeparator_iff
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_2f.hex_8a.Thm_Erdos910_Rudin_Plane_lemma2
import Theorems.hex_9f.hex_f4.Thm_Erdos910_Rudin_Plane_exists_root_box
import Theorems.hex_2b.hex_8d.Thm_Erdos910_Rudin_Plane_exists_section_mem
import Theorems.hex_92.hex_d0.Thm_Erdos910_Rudin_Plane_stepA
import Theorems.hex_fd.hex_26.Thm_Erdos910_Rudin_Plane_stepB
import Theorems.hex_6e.hex_cf.Thm_Erdos910_Rudin_Plane_mem_TT
import Theorems.hex_2b.hex_28.Thm_Erdos910_Rudin_Plane_TT_star

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

end RudinSeq

end Erdos910.Rudin
end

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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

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

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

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

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem relOpen_heights : RelOpen U (heights U) :=
  ⟨subset_rfl, fun _ _ => ⟨1, one_pos, fun _ h _ => h⟩⟩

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

section tools

variable {U : Section Q}

theorem RelOpen.exists_open {C : Set ℝ} (hC : RelOpen U C) :
    ∃ O : Set ℝ, IsOpen O ∧ C = heights U ∩ O := by
  choose! ε hε hεC using hC.2
  refine ⟨⋃ y ∈ C, Ioo (y - ε y) (y + ε y), isOpen_biUnion fun _ _ => isOpen_Ioo,
    Subset.antisymm (fun y hy => ⟨hC.1 hy, mem_biUnion hy ⟨by linarith [hε y hy],
      by linarith [hε y hy]⟩⟩) ?_⟩
  rintro y' ⟨hy'H, hy'O⟩
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 hy'O
  exact hεC y hy y' hy'H (by rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2])

end tools

section pbox

variable {U : Section Q}

end pbox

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

/-- A sequence built by dependent choice. -/
theorem exists_seq {α : Type*} {P : α → Prop} {R : ℕ → α → α → Prop} (x0 : α) (h0 : P x0)
    (h : ∀ n x, P x → ∃ y, P y ∧ R n x y) :
    ∃ f : ℕ → α, f 0 = x0 ∧ (∀ n, P (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  let g : ℕ → {x // P x} := fun n => Nat.rec ⟨x0, h0⟩
    (fun n x => ⟨Classical.choose (h n x.1 x.2), (Classical.choose_spec (h n x.1 x.2)).1⟩) n
  exact ⟨fun n => (g n).1, rfl, fun n => (g n).2,
    fun n => (Classical.choose_spec (h n (g n).1 (g n).2)).2⟩

theorem isCompact_rect_prime (L : ℕ) : IsCompact (rect L) := isCompact_Icc.prod isCompact_Icc

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem PD_rel : ∃ O : Set (ℝ × ℝ), IsOpen O ∧
    PD U r f = Islice (base planeHomeomorph) (U.k + 1) ∩ O := by
  have hO : ∀ n, ∀ β ∈ (f n).L, ∃ O : Set ℝ, IsOpen O ∧ β.C = heights U ∩ O :=
    fun n β hβ => ((hI n).ok β hβ).2.2.2.exists_open
  choose! Oβ hOβ hCβ using hO
  refine ⟨{p | p.1 < U.i + r} ∪ ⋃ n, ⋃ β ∈ (f n).L, {p | p.1 < β.a} ∩ Prod.snd ⁻¹' Oβ n β,
    (isOpen_lt continuous_fst continuous_const).union (isOpen_iUnion fun n => isOpen_biUnion
      fun β hβ => (isOpen_lt continuous_fst continuous_const).inter
        ((hOβ n β hβ).preimage continuous_snd)), ?_⟩
  ext ⟨x, y⟩
  simp only [PD, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion, mem_preimage, exists_prop]
  constructor
  · rintro ⟨hp, h | ⟨n, β, hβ, hx, hy⟩⟩
    · exact ⟨hp, Or.inl h⟩
    · rw [hCβ n β hβ] at hy
      exact ⟨hp, Or.inr ⟨n, β, hβ, hx, hy.2⟩⟩
  · rintro ⟨hp, h | ⟨n, β, hβ, hx, hy⟩⟩
    · exact ⟨hp, Or.inl h⟩
    · refine ⟨hp, ?_⟩
      by_cases hxr : x < U.i + r
      · exact Or.inl hxr
      · push Not at hxr
        have hok := (hI n).ok β hβ
        have hyH : y ∈ heights U := (mem_Islice_iff U (x := x)
          ⟨by linarith, by linarith [hok.2.1, hok.2.2.1]⟩).1 hp
        exact Or.inr ⟨n, β, hβ, hx, by rw [hCβ n β hβ]; exact ⟨hyH, hy⟩⟩

theorem D_rel : ∃ O' : Set E, IsOpen O' ∧ (stage U.k).φ '' PD U r f = Q.I ∩ O' := by
  obtain ⟨O, hO, hPD⟩ := PD_rel hr hI hR
  have hIs := Islice_subset_rect (base planeHomeomorph) (U.k + 1)
  have hinj := (stage U.k).emb.inj
  have hK : IsCompact ((stage U.k).φ '' (rect (stage U.k).L \ O)) :=
    ((isCompact_rect_prime _).diff hO).image_of_continuousOn ((stage U.k).emb.cont.mono sdiff_subset)
  refine ⟨((stage U.k).φ '' (rect (stage U.k).L \ O))ᶜ, hK.isClosed.isOpen_compl, ?_⟩
  rw [I_eq U.k, hPD]
  ext z
  constructor
  · rintro ⟨p, ⟨hpI, hpO⟩, rfl⟩
    refine ⟨⟨p, hpI, rfl⟩, ?_⟩
    rintro ⟨p', ⟨hp'r, hp'O⟩, he⟩
    exact hp'O (hinj hp'r (hIs hpI) he ▸ hpO)
  · rintro ⟨⟨p, hpI, rfl⟩, hz⟩
    refine ⟨p, ⟨hpI, ?_⟩, rfl⟩
    by_contra hpO
    exact hz ⟨p, ⟨hIs hpI, hpO⟩, rfl⟩

theorem PD_le : closure (PD U r f) ⊆ {p | p.1 ≤ U.j + 1 - r} := by
  refine closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
  rintro ⟨x, y⟩ ⟨-, h | ⟨n, β, hβ, hx, -⟩⟩
  · have := (hI 0).cover
    obtain ⟨y₀, hy₀⟩ := heights_nonempty U
    obtain ⟨β, hβ, -⟩ := (hI 0).cover y₀ hy₀
    have := (hI 0).ok β hβ
    show x ≤ _
    linarith [(hI 0).lo β hβ, (hI 0).hi β hβ, this.2.1]
  · show x ≤ _
    linarith [(hI n).hi β hβ, ((hI n).ok β hβ).2.1]

theorem PD_sub : closure (PD U r f) ⊆ Islice (base planeHomeomorph) (U.k + 1) :=
  closure_minimal (fun _ h => h.1) (isClosed_Islice _ _)

theorem closure_D : closure ((stage U.k).φ '' PD U r f) ⊆
    (stage U.k).φ '' closure (PD U r f) := by
  have hsub := (PD_sub hr hI hR).trans (Islice_subset_rect (base planeHomeomorph) (U.k + 1))
  refine closure_minimal (image_mono subset_closure) ?_
  exact (((isCompact_rect_prime _).of_isClosed_subset isClosed_closure hsub).image_of_continuousOn
    ((stage U.k).emb.cont.mono hsub)).isClosed

theorem TT_subset : TT U r f ⊆ U.carrier := by
  intro z hz
  obtain ⟨x, y, rfl, h1, h2, hy, -⟩ := mem_TT hr hI hR hz
  exact mem_carrier_of U ⟨by linarith, by linarith⟩ hy

theorem TT_sep : IsSeparator Q.I (TT U r f) := by
  obtain ⟨O', hO', hD⟩ := D_rel hr hI hR
  set D := (stage U.k).φ '' PD U r f with hDdef
  have hDI : D ⊆ Q.I := by rw [hD]; exact inter_subset_left
  have hIc : IsClosed Q.I := Q.isCompact_I.isClosed
  have hcDI : closure D ⊆ Q.I := closure_minimal hDI hIc
  have hTeq : TT U r f = closure D ∩ O'ᶜ := by
    ext z
    simp only [TT, ← hDdef, mem_sdiff, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hz, hzD⟩; exact ⟨hz, fun h => hzD (by rw [hD]; exact ⟨hcDI hz, h⟩)⟩
    · rintro ⟨hz, hzO⟩; exact ⟨hz, fun h => hzO (by rw [hD] at h; exact h.2)⟩
  rw [isSeparator_iff]
  refine ⟨by rw [hTeq]; exact isClosed_closure.inter hO'.isClosed_compl,
    fun z hz => hcDI hz.1, fun hpc => ?_⟩
  obtain ⟨y₀, hy₀⟩ := heights_nonempty U
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hz₀ : (stage U.k).φ ((U.i : ℝ), y₀) ∈ D :=
    ⟨_, ⟨(mem_Islice_iff U (x := U.i) ⟨le_rfl, by linarith⟩).2 hy₀, Or.inl (by
      show (U.i : ℝ) < U.i + r; linarith)⟩, rfl⟩
  have hz₁ : (stage U.k).φ ((U.j : ℝ) + 1, y₀) ∉ closure D := by
    intro h
    obtain ⟨p, hp, he⟩ := closure_D hr hI hR h
    have hpr := Islice_subset_rect (base planeHomeomorph) (U.k + 1) (PD_sub hr hI hR hp)
    have := (stage U.k).emb.inj hpr (mem_rect_U U ⟨by linarith, le_rfl⟩
      (heights_subset_Icc U hy₀)) he
    have hle := PD_le hr hI hR hp
    rw [this] at hle
    simp only [mem_ofPred_eq] at hle
    linarith
  obtain ⟨z, ⟨hzI, -⟩, hzO, hzc⟩ := hpc O' (closure D)ᶜ hO' isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases hzc : z ∈ closure D
      · left
        have : z ∈ D := by_contra fun h => hz.2 ⟨hzc, h⟩
        rw [hD] at this; exact this.2
      · exact Or.inr hzc)
    ⟨_, ⟨hDI hz₀, fun h => h.2 hz₀⟩, by rw [hD] at hz₀; exact hz₀.2⟩
    ⟨_, ⟨mem_I_of_heights U ⟨by linarith, le_rfl⟩ hy₀, fun h => hz₁ h.1⟩, hz₁⟩
  exact hzc (subset_closure (by rw [hD]; exact ⟨hzI, hzO⟩))

theorem TT_disj_A {eA : ℕ → E} (heA : A ⊆ range eA)
    (hTa : ∀ i, ATask A U (eA i) (f (2 * i + 1))) : Disjoint (TT U r f) A := by
  refine Set.disjoint_left.2 fun z hz hzA => ?_
  obtain ⟨x, y, rfl, h1, h2, hy, hkey⟩ := mem_TT hr hI hR hz
  obtain ⟨i, hi⟩ := heA hzA
  obtain ⟨Z, hZ, hyZ⟩ := (hI (2 * i + 1)).cover y hy
  have hx : x ∈ Ioo (U.i : ℝ) (U.j + 1) := ⟨by linarith, by linarith⟩
  exact hTa i (hi ▸ hzA) x y hi hx hy Z hZ hyZ (hkey _ Z hZ hyZ)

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
theorem solution {A B : Set E} (hB : B ⊆ Q.I)
    (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    (hc : (A ∪ B).Countable) (hbad : (B \ Q.bad).Nonempty)
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty) :
    ∃ T, IsSeparator Q.I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator Q.I S → Disjoint S B →
        ∀ U ∈ Q.G S, ∃ V ∈ Q.G S, V.carrier ⊆ U.carrier ∧ V.carrier ∩ S ∩ T = ∅ := by
  obtain ⟨b, hbB, hbbad⟩ := hbad
  obtain ⟨W₀, hbW⟩ := exists_section_mem (hB hbB) hbbad
  obtain ⟨U, S0, -, hS0, hS0A, hUG, hlam0⟩ := h2 W₀ ⟨b, hbW, hbB⟩
  obtain ⟨r, hr, hrr, hG0⟩ := exists_root_box hS0.1 hUG
  obtain ⟨eA, heA⟩ : ∃ eA : ℕ → E, A ⊆ range eA :=
    Set.countable_iff_exists_subset_range.1 (hc.mono subset_union_left)
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℚ × ℚ, Function.Surjective e := exists_surjective_nat _
  set Ω : ℕ → ℝ × ℝ := fun m => (((e m).1 : ℝ), ((e m).2 : ℝ)) with hΩdef
  have hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)) := fun q₁ q₂ => by
    obtain ⟨m, hm⟩ := he (q₁, q₂)
    exact ⟨m, by simp only [hΩdef, hm]⟩
  set β₀ : Box := ⟨U.i + r, U.j + 1 - r, heights U⟩ with hβ₀def
  set st₀ : St := ⟨{β₀}, fun _ => none⟩ with hst₀def
  have hI₀ : Inv A B U r Ω st₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro β rfl
      exact ⟨show (U.i : ℝ) < U.i + r by linarith, hrr,
        show (U.j : ℝ) + 1 - r < U.j + 1 by linarith, relOpen_heights U⟩
    · rintro β rfl; exact ⟨S0, hS0, hS0A, hG0, hlam0⟩
    · rintro β rfl; exact le_rfl
    · rintro β rfl; exact le_rfl
    · rintro β rfl β' rfl h; exact absurd rfl h
    · intro y hy; exact ⟨β₀, rfl, hy⟩
    · refine Set.finite_empty.subset ?_
      rintro y ⟨m, x, h⟩; cases h
    · intro m x y h; cases h
    · intro m x y h; cases h
    · intro m m' x x' y h; cases h
  let Task : ℕ → St → Prop := fun n st => if n % 2 = 0 then ATask A U (eA (n / 2)) st
    else BTask U Ω (Nat.unpair (n / 2)).1 (Nat.unpair (n / 2)).2 st
  obtain ⟨f, -, hfI, hfR⟩ := exists_seq (P := Inv A B U r Ω)
    (R := fun n st st' => Rel st st' ∧ Task n st') st₀ hI₀ (fun n st hst => by
      by_cases hn : n % 2 = 0
      · obtain ⟨st', h1, h2', h3⟩ := stepA hcomp hst (eA (n / 2))
        exact ⟨st', h1, h2', by simp only [Task, if_pos hn]; exact h3⟩
      · obtain ⟨st', h1, h2', h3⟩ := stepB h2 hst (Nat.unpair (n / 2)).1 (Nat.unpair (n / 2)).2
        exact ⟨st', h1, h2', by simp only [Task, if_neg hn]; exact h3⟩)
  have hR : ∀ n, Rel (f n) (f (n + 1)) := fun n => (hfR n).1
  have hTa : ∀ i, ATask A U (eA i) (f (2 * i + 1)) := fun i => by
    have := (hfR (2 * i)).2
    simp only [Task] at this
    rwa [if_pos (by omega), show 2 * i / 2 = i by omega] at this
  have hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)) := fun m k => by
    have := (hfR (2 * Nat.pair m k + 1)).2
    simp only [Task] at this
    rwa [if_neg (by omega), show (2 * Nat.pair m k + 1) / 2 = Nat.pair m k by omega,
      Nat.unpair_pair] at this
  refine ⟨TT U r f, TT_sep hr hfI hR, TT_disj_A hr hfI hR heA hTa, fun S hS hSB U' hU' => ?_⟩
  obtain ⟨V, hV, hVU, hVe⟩ := lemma2 (S := S) (TT_subset hr hfI hR)
    (fun X hX => TT_star hr hfI hR hΩ hTb hS hSB hX) U' hU'
  refine ⟨V, hV, hVU, ?_⟩
  rw [← hVe]; ext; simp only [mem_inter_iff]; tauto
