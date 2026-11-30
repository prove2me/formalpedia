-- Prove2me | Definitions.hex_d1.hex_c7.Def_ZFC_ops
-- name    : ZFC_ops
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:14:21.196074+00:00
-- url     : https://prove2.me/theorems/d1c74239-1537-5720-8f3b-d1e6f22c52c9
-- title:
--   Separation (`sep`), powerset, union and intersection of ZFC sets
-- statement:
--   The set-construction bundle: **separation** `sep` ($\{x \in a \mid p\ x\}$), the **powerset** $\mathcal{P}(x)$, the **union** $\bigcup_0 x$ and **intersection** $\bigcap_0 x$ of a set of sets (with scoped notations `⋃₀`/`⋂₀`, $\bigcap_0 \varnothing = \varnothing$ by convention), and the binary operations $\cup$, $\cap$, $\setminus$ with their instances. Each operation is a `Quotient.map` of its pre-set counterpart together with an explicit respect proof (a bisimulation), so the operations are well defined on equivalence classes.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

/-!
# Separation (`sep`), powerset, union and intersection of ZFC sets

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

variable {x y z : ZFC.{u}}

open PSet

/-- `{x ∈ a | p x}` is the set of elements in `a` satisfying `p` -/
protected def sep (p : ZFC → Prop) : ZFC → ZFC :=
  Quotient.map (PSet.sep fun y => p (mk y))
    fun ⟨α, A⟩ ⟨β, B⟩ ⟨αβ, βα⟩ =>
      ⟨fun ⟨a, pa⟩ =>
        let ⟨b, hb⟩ := αβ a
        ⟨⟨b, by simpa only [mk_func, ← ZFC.sound hb]⟩, hb⟩,
        fun ⟨b, pb⟩ =>
        let ⟨a, ha⟩ := βα b
        ⟨⟨a, by simpa only [mk_func, ZFC.sound ha]⟩, ha⟩⟩

-- Porting note: the { x | p x } notation appears to be disabled in Lean 4.
instance : Sep ZFC ZFC :=
  ⟨ZFC.sep⟩

/-- The powerset operation, the collection of subsets of a ZFC set -/
def powerset : ZFC → ZFC :=
  Quotient.map PSet.powerset
    fun ⟨_, A⟩ ⟨_, B⟩ ⟨αβ, βα⟩ =>
      ⟨fun p =>
        ⟨{ b | ∃ a, a ∈ p ∧ Equiv (A a) (B b) }, fun ⟨a, pa⟩ =>
          let ⟨b, ab⟩ := αβ a
          ⟨⟨b, a, pa, ab⟩, ab⟩,
          fun ⟨_, a, pa, ab⟩ => ⟨⟨a, pa⟩, ab⟩⟩,
        fun q =>
        ⟨{ a | ∃ b, b ∈ q ∧ Equiv (A a) (B b) }, fun ⟨_, b, qb, ab⟩ => ⟨⟨b, qb⟩, ab⟩, fun ⟨b, qb⟩ =>
          let ⟨a, ab⟩ := βα b
          ⟨⟨a, b, qb, ab⟩, ab⟩⟩⟩

theorem sUnion_lem {α β : Type u} (A : α → PSet) (B : β → PSet) (αβ : ∀ a, ∃ b, Equiv (A a) (B b)) :
    ∀ a, ∃ b, Equiv ((sUnion ⟨α, A⟩).Func a) ((sUnion ⟨β, B⟩).Func b)
  | ⟨a, c⟩ => by
    let ⟨b, hb⟩ := αβ a
    induction ea : A a with | _ γ Γ
    induction eb : B b with | _ δ Δ
    rw [ea, eb] at hb
    obtain ⟨γδ, δγ⟩ := hb
    let c : (A a).Type := c
    let ⟨d, hd⟩ := γδ (by rwa [ea] at c)
    use ⟨b, Eq.ndrec d (Eq.symm eb)⟩
    change PSet.Equiv ((A a).Func c) ((B b).Func (Eq.ndrec d eb.symm))
    match A a, B b, ea, eb, c, d, hd with
    | _, _, rfl, rfl, _, _, hd => exact hd

/-- The union operator, the collection of elements of elements of a ZFC set. Uses `⋃₀` notation,
scoped under the `ZFC` namespace.
-/
def sUnion : ZFC → ZFC :=
  Quotient.map PSet.sUnion
    fun ⟨_, A⟩ ⟨_, B⟩ ⟨αβ, βα⟩ =>
      ⟨sUnion_lem A B αβ, fun a =>
        Exists.elim
          (sUnion_lem B A (fun b => Exists.elim (βα b) fun c hc => ⟨c, PSet.Equiv.symm hc⟩) a)
          fun b hb => ⟨b, PSet.Equiv.symm hb⟩⟩

@[inherit_doc]
scoped prefix:110 "⋃₀ " => ZFC.sUnion

/-- The intersection operator, the collection of elements in all of the elements of a ZFC set. We
define `⋂₀ ∅ = ∅`. Uses `⋂₀` notation, scoped under the `ZFC` namespace. -/
def sInter (x : ZFC) : ZFC := (⋃₀ x).sep (fun y => ∀ z ∈ x, y ∈ z)

@[inherit_doc]
scoped prefix:110 "⋂₀ " => ZFC.sInter

/-- The binary union operation -/
protected def union (x y : ZFC.{u}) : ZFC.{u} :=
  ⋃₀ {x, y}

/-- The binary intersection operation -/
protected def inter (x y : ZFC.{u}) : ZFC.{u} :=
  ZFC.sep (fun z => z ∈ y) x -- { z ∈ x | z ∈ y }

/-- The set difference operation -/
protected def diff (x y : ZFC.{u}) : ZFC.{u} :=
  ZFC.sep (fun z => z ∉ y) x -- { z ∈ x | z ∉ y }

instance : Union ZFC :=
  ⟨ZFC.union⟩

instance : Inter ZFC :=
  ⟨ZFC.inter⟩

instance : SDiff ZFC :=
  ⟨ZFC.diff⟩

@[simp] lemma sUnion_pair (x y : ZFC.{u}) : ⋃₀ ({x, y} : ZFC.{u}) = x ∪ y := rfl

@[simp] lemma sep_mem (x y : ZFC.{u}) : x.sep (· ∈ y) = x ∩ y := rfl
@[simp] lemma sep_notMem (x y : ZFC.{u}) : x.sep (· ∉ y) = x \ y := rfl

end ZFC


