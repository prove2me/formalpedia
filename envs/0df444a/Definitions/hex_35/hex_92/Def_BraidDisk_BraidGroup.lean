-- Prove2me | Definitions.hex_35.hex_92.Def_BraidDisk_BraidGroup
-- name    : BraidDisk_BraidGroup
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T01:59:52.015324+00:00
-- url     : https://prove2.me/theorems/35923b73-a499-4e4a-97af-cfee49aba7b0
-- title:
--   Isotopy of braids and the braid group $B_n$ of the unit disk
-- statement:
--   Two geometric $n$-braids $eta, \beta'$ are **equivalent** — written $\beta \sim \beta'$, the source's Definição 2.1.5 — when $\beta$ deforms into $\beta'$ through a continuous family of geometric $n$-braids that fixes the top face: formally, when there exists a map $[0,1] \to$ (strand tuples) whose every time slice again satisfies the braid conditions of `GeoBraid n`, starts at $\beta$, and ends at $\beta'$. The relation `Isotopic` is defined by the structure `BraidIsotopy`.
--
--   The **braid group of the unit disk** is then the quotient of geometric $n$-braids by this equivalence, `BraidGroup n := Quotient` of the isotopy setoid: its elements are the classes $[\beta]$ (`braidClass`), and the quotient map sends a geometric braid to its class. This is the group the source denotes $B_n$ before endowing it with its group structure.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.1, Definições 2.1.4–2.1.5, pp. 35–37

import Mathlib
import Definitions.hex_8d.hex_34.Def_BraidDisk_GeoBraid

/-!
# Equivalence of geometric braids and the braid group as a quotient

This file formalizes Definição 2.1.5 (equivalência de tranças) and the quotient
construction of $B_n$ (sections 2.1.2 and 2.2 of the source).

Definição 2.1.5 declares two $n$-braids equivalent ($\beta \sim \beta'$) when $\beta$
can be deformed into $\beta'$ by a finite sequence of elementary moves $\Omega^{\pm 1}$
inside the cube; the source identifies this relation with ambient isotopy
("formalmente chamada de isotopia ambiente", Resumo, p. v).  We encode
$\beta \sim \beta'$ as ambient isotopy through geometric braids fixing the anchor
points pointwise: a continuous one-parameter family of geometric braids, all with the
same induced permutation, joining $\beta$ to $\beta'$.

Proposição 2.1.6 (~ is an equivalence relation) is proved here, and $B_n$ is defined
as the set of isotopy classes.
-/

namespace BraidDisk

open scoped unitInterval
open Set

/-- The braid conditions of Definição 2.1.2 for a raw strand tuple with a given
permutation: each strand starts at $A_i$, ends at $B_{\pi(i)}$, is continuous and
stays inside the unit square, and distinct strands never meet in a level plane. -/
def BraidTuple (n : ℕ) (π : Equiv.Perm (Fin n))
    (d : Fin n → I → ℝ × ℝ) : Prop :=
  (∀ i : Fin n, d i 0 = anchor n i) ∧
  (∀ i : Fin n, d i 1 = anchor n (π i)) ∧
  (∀ i : Fin n, Continuous (d i)) ∧
  (∀ i : Fin n, ∀ z : I, (d i z).1 ∈ Icc 0 1) ∧
  (∀ (t : I) (i j : Fin n), i ≠ j → d i t ≠ d j t)

/-- The strand family of a geometric braid. -/
def GeoBraid.strand {n : ℕ} (β : GeoBraid n) : Fin n → I → ℝ × ℝ :=
  β.toBraidData.strand

/-- The permutation induced by a geometric braid (Observação 2.1.3). -/
def GeoBraid.π {n : ℕ} (β : GeoBraid n) : Equiv.Perm (Fin n) :=
  β.toBraidData.π

/-- A deformation of $\beta$ into $\beta'$ through geometric braids (Definição 2.1.5):
a family of strand families, jointly continuous in the deformation parameter $t$ and
the height $z$, which is a geometric braid with the permutation $\pi_\beta$ at every
instant, equal to $\beta$ at $t = 0$ and to $\beta'$ at $t = 1$. -/
structure BraidIsotopy {n : ℕ} (β β' : GeoBraid n) where
  toFun : I → Fin n → I → ℝ × ℝ
  cont : ∀ i : Fin n, Continuous (fun p : I × I => toFun p.1 i p.2)
  braid_at : ∀ t : I, BraidTuple n β.π (toFun t)
  at_zero : ∀ (i : Fin n) (z : I), toFun 0 i z = β.strand i z
  at_one : ∀ (i : Fin n) (z : I), toFun 1 i z = β'.strand i z

/-- The deformation relation of Definição 2.1.5: $\beta \sim \beta'$ iff there is a
continuous one-parameter family of geometric braids, all with the same induced
permutation $\pi_\beta = \pi_{\beta'}$ and with the anchor points fixed pointwise at
every instant, joining $\beta$ to $\beta'$. -/
def Isotopic {n : ℕ} (β β' : GeoBraid n) : Prop :=
  β.π = β'.π ∧ Nonempty (BraidIsotopy β β')

theorem braidTuple_of_geoBraid {n : ℕ} (β : GeoBraid n) :
    BraidTuple n β.π β.strand :=
  ⟨β.cond.1, β.cond.2.1, β.cond.2.2.1, β.cond.2.2.2.1, β.cond.2.2.2.2⟩

/-- Continuity of a map out of `Fin n × I` follows from continuity of each strand
slice, because the strand index is discrete. -/
theorem continuous_prod_discrete_fst {X Y Z : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X × Y → Z} (h : ∀ x : X, Continuous (fun y => f (x, y))) : Continuous f := by
  rw [continuous_def]
  intro u hu
  have key : f ⁻¹' u = ⋃ x : X, ({x} ×ˢ ((fun y => f (x, y)) ⁻¹' u)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff]
    constructor
    · exact fun hp => ⟨p.1, rfl, hp⟩
    · rintro ⟨x, hx, hp⟩
      rw [← hx] at hp
      exact hp
  rw [key]
  refine isOpen_iUnion fun x => ?_
  exact (isOpen_discrete {x}).prod ((h x).isOpen_preimage u hu)

theorem two_mul_mem (t : I) (h : (t : ℝ) ≤ 1 / 2) : (2 : ℝ) * t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.1], by linarith⟩

theorem two_mul_sub_one_mem (t : I) (h : (1 : ℝ) / 2 ≤ t) :
    (2 : ℝ) * t - 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [t.2.2]⟩

/-- The clipped doubling $t \mapsto \min(2t, 1)$ of the unit interval: continuous,
and equal to $2t$ on the lower half. -/
theorem isoDouble_mem (t : I) : min ((2 : ℝ) * t) 1 ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ 2 * t := by nlinarith [t.2.1]
  constructor
  · rcases le_or_gt ((2:ℝ) * t) (1:ℝ) with h | h
    · rw [min_eq_left h]; exact h0
    · rw [min_eq_right (le_of_lt h)]; exact zero_le_one
  · rcases le_or_gt ((2:ℝ) * t) (1:ℝ) with h | h
    · rw [min_eq_left h]; exact h
    · rw [min_eq_right (le_of_lt h)]

noncomputable def isoDouble (t : I) : I := ⟨min ((2 : ℝ) * t) 1, isoDouble_mem t⟩

theorem isoDouble_continuous : Continuous isoDouble :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min
    continuous_const) fun _ => isoDouble_mem _

theorem isoDouble_eq (t : I) (h : (t : ℝ) ≤ 1 / 2) :
    isoDouble t = ⟨(2 : ℝ) * t, two_mul_mem t h⟩ := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * t) 1 = 2 * t
  exact min_eq_left (by linarith : (2:ℝ) * t ≤ 1)

theorem isoDouble_zero : isoDouble 0 = 0 := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * 0) 1 = 0
  simp

/-- The clipped doubling $t \mapsto \max(2t - 1, 0)$ of the unit interval: continuous,
and equal to $2t - 1$ on the upper half. -/
theorem isoDoubleSub_mem (t : I) : max ((2 : ℝ) * t - 1) 0 ∈ Icc (0 : ℝ) 1 := by
  have h1 : (2 : ℝ) * t - 1 ≤ 1 := by nlinarith [t.2.2]
  constructor
  · rcases le_or_gt ((2:ℝ) * t - 1) (0:ℝ) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_lt h)]; exact le_of_lt h
  · rcases le_or_gt ((2:ℝ) * t - 1) (0:ℝ) with h | h
    · rw [max_eq_right h]; exact zero_le_one
    · rw [max_eq_left (le_of_lt h)]; exact h1

noncomputable def isoDoubleSub (t : I) : I :=
  ⟨max ((2 : ℝ) * t - 1) 0, isoDoubleSub_mem t⟩

theorem isoDoubleSub_continuous : Continuous isoDoubleSub :=
  Continuous.subtype_mk
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
      continuous_const) fun _ => isoDoubleSub_mem _

theorem isoDoubleSub_eq (t : I) (h : 1 / 2 ≤ (t : ℝ)) :
    isoDoubleSub t = ⟨(2 : ℝ) * t - 1, two_mul_sub_one_mem t h⟩ := by
  refine Subtype.ext ?_
  show max ((2 : ℝ) * t - 1) 0 = 2 * t - 1
  exact max_eq_left (show (0:ℝ) ≤ 2 * t - 1 by linarith)

theorem isoDoubleSub_one : isoDoubleSub 1 = 1 := by
  refine Subtype.ext ?_
  show max ((2 : ℝ) * 1 - 1) 0 = 1
  rw [max_eq_left (show (0:ℝ) ≤ 2 * 1 - 1 by norm_num)]
  norm_num

/-- Proposição 2.1.6: the deformation relation is an equivalence relation. -/
theorem isotopic_equivalence (n : ℕ) :
    Equivalence (Isotopic (n := n)) := by
  constructor
  · intro β
    exact ⟨rfl, ⟨⟨fun _ i z => β.strand i z, fun i => (β.cond.2.2.1 i).comp continuous_snd,
      fun _ => braidTuple_of_geoBraid β, fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩
  · rintro β β' ⟨hπ, ⟨F⟩⟩
    obtain ⟨F, hFc, hFb, hF0, hF1⟩ := F
    refine ⟨hπ.symm, ⟨⟨fun t i z => F (unitInterval.symm t) i z, fun i => ?_,
      fun t => ?_, ?_, ?_⟩⟩⟩
    · exact (hFc i).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    · rw [← hπ]
      exact hFb (unitInterval.symm t)
    · intro i z
      show F (unitInterval.symm 0) i z = β'.strand i z
      rw [unitInterval.symm_zero]
      exact hF1 i z
    · intro i z
      show F (unitInterval.symm 1) i z = β.strand i z
      rw [unitInterval.symm_one]
      exact hF0 i z
  · rintro β β' β'' ⟨hπ1, ⟨F⟩⟩ ⟨hπ2, ⟨G⟩⟩
    obtain ⟨F, hFc, hFb, hF0, hF1⟩ := F
    obtain ⟨G, hGc, hGb, hG0, hG1⟩ := G
    have hπ : β.π = β''.π := by rw [hπ1, hπ2]
    refine ⟨hπ, ⟨⟨fun t i z =>
      if (t : ℝ) ≤ 1 / 2 then F (isoDouble t) i z
      else G (isoDoubleSub t) i z, fun i => ?_, fun t => ?_, ?_, ?_⟩⟩⟩
    · refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
      · exact (hFc i).comp
          ((isoDouble_continuous.comp continuous_fst).prodMk continuous_snd)
      · exact (hGc i).comp
          ((isoDoubleSub_continuous.comp continuous_fst).prodMk continuous_snd)
      · exact continuous_subtype_val.comp continuous_fst
      · exact continuous_const
      · intro p hp
        have e1 : isoDouble p.1 = 1 := by
          refine Subtype.ext ?_
          exact min_eq_right (show (1 : ℝ) ≤ 2 * (p.1 : I) by linarith)
        have e2 : isoDoubleSub p.1 = 0 := by
          refine Subtype.ext ?_
          exact max_eq_right (show (2 : ℝ) * (p.1 : I) - 1 ≤ 0 by linarith)
        rw [e1, e2, hF1 i p.2, hG0 i p.2]
    · split
      · rename_i h
        rw [isoDouble_eq t h]
        exact hFb ⟨(2 : ℝ) * t, two_mul_mem t h⟩
      · rename_i h
        have ht : (1 : ℝ) / 2 ≤ t := by simp only [not_le] at h; linarith
        rw [isoDoubleSub_eq t ht, hπ1]
        exact hGb ⟨(2 : ℝ) * t - 1, two_mul_sub_one_mem t ht⟩
    · intro i z
      split
      · rw [isoDouble_zero]
        exact hF0 i z
      · rename_i h
        exact absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h
    · intro i z
      split
      · rename_i h
        exact absurd h (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2)
      · rw [isoDoubleSub_one]
        exact hG1 i z

/-- The setoid of isotopy classes of geometric $n$-braids (Proposição 2.1.6). -/
instance instSetoidGeoBraid (n : ℕ) : Setoid (GeoBraid n) where
  r := Isotopic
  iseqv := isotopic_equivalence n

/-- The braid group $B_n$ of the source (section 2.2): the set of isotopy classes of
geometric $n$-braids. -/
def BraidGroup (n : ℕ) : Type := Quotient (instSetoidGeoBraid n)

/-- The class in $B_n$ of a geometric $n$-braid. -/
def braidClass {n : ℕ} (β : GeoBraid n) : BraidGroup n := Quotient.mk _ β

end BraidDisk


