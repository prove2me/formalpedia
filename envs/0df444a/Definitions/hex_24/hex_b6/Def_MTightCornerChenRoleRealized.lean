-- Prove2me | Definitions.hex_24.hex_b6.Def_MTightCornerChenRoleRealized
-- name    : MTightCornerChenRoleRealized
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:06:45.213208+00:00
-- url     : https://prove2.me/theorems/24b62d85-6bd3-5a6f-ad7f-b21497367835
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRoleRealized
-- statement:
--   Module `Submission.TightCorner.ChenRoleRealized` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRoleRealized.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_68.hex_02.Def_MTightCornerChenRoleReindex

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- The role code uses just the date and whether the actual phase occurrence
was kept. The witnesses are disjoint from the generator labels. -/
noncomputable def chenRealizedRole {L G Z : Type*} {a : ℤ} {ε : Fin 2}
    (gi : G → L) (zi : Z → L) (ν : G → ℤ) (keep : G → Bool) (e : L) : Fin 6 :=
  Function.extend (Sum.elim gi zi) (Sum.elim (fun i => if ν i = a then 1 else
    if keep i then (if ν i % 2 = (ε.val : ℤ) then 2 else 3) else 4) (fun _ => 5)) (fun _ => 0) e

theorem chenRealizedRole_gen {L G Z : Type*} {a : ℤ} {ε : Fin 2}
    (gi : G → L) (zi : Z → L) (ν : G → ℤ) (keep : G → Bool)
    (hmov : Function.Injective (Sum.elim gi zi)) (i : G) :
    chenRealizedRole (a := a) (ε := ε) gi zi ν keep (gi i) = if ν i = a then 1 else
      if keep i then (if ν i % 2 = (ε.val : ℤ) then 2 else 3) else 4 := by
  unfold chenRealizedRole
  exact hmov.extend_apply _ _ (.inl i)

theorem chenRealizedRole_wit {L G Z : Type*} {a : ℤ} {ε : Fin 2}
    (gi : G → L) (zi : Z → L) (ν : G → ℤ) (keep : G → Bool)
    (hmov : Function.Injective (Sum.elim gi zi)) (j : Z) :
    chenRealizedRole (a := a) (ε := ε) gi zi ν keep (zi j) = 5 := by
  unfold chenRealizedRole
  exact hmov.extend_apply _ _ (.inr j)

/-- Even if the generator and witness choices were made after the bits were
revealed, their realized sets are exactly the ones parsed from the code. -/
theorem chenRealizedRole_classes {L G Z : Type*} [Fintype L] [DecidableEq L]
    {a : ℤ} {ε : Fin 2} (gi : G → L) (zi : Z → L) (ν : G → ℤ) (keep : G → Bool)
    (hmov : Function.Injective (Sum.elim gi zi)) (e : L) :
    let r := chenRealizedRole (a := a) (ε := ε) gi zi ν keep
    (e ∈ chenRoleGenerators r ↔ e ∈ range gi) ∧
    (e ∈ recordSixRoleAssignmentClass r 5 ↔ e ∈ range zi) := by
  intro r
  rw [mem_chenRoleGenerators]
  simp only [recordSixRoleAssignmentClass, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : e ∈ range (Sum.elim gi zi)
  · obtain ⟨i | j, rfl⟩ := he
    · have hn : gi i ∉ range zi := by
        rintro ⟨j, hj⟩
        have he := hmov (show Sum.elim gi zi (.inr j) = Sum.elim gi zi (.inl i) from hj)
        cases he
      change (r (gi i) = 1 ∨ r (gi i) = 2 ∨ r (gi i) = 3 ∨ r (gi i) = 4 ↔ gi i ∈ range gi) ∧
        (r (gi i) = 5 ↔ gi i ∈ range zi)
      rw [show r (gi i) = _ from chenRealizedRole_gen gi zi ν keep hmov i]
      have hh : gi i ∈ range gi := mem_range_self _
      by_cases ha : ν i = a <;> by_cases hk : keep i = true <;>
        by_cases hp : ν i % 2 = (ε.val : ℤ) <;> simp [ha, hk, hp, hh, hn]
    · have hn : zi j ∉ range gi := by
        rintro ⟨i, hi⟩
        have he := hmov (show Sum.elim gi zi (.inl i) = Sum.elim gi zi (.inr j) from hi)
        cases he
      change (r (zi j) = 1 ∨ r (zi j) = 2 ∨ r (zi j) = 3 ∨ r (zi j) = 4 ↔ zi j ∈ range gi) ∧
        (r (zi j) = 5 ↔ zi j ∈ range zi)
      rw [show r (zi j) = 5 from chenRealizedRole_wit gi zi ν keep hmov j]
      simp [hn, mem_range_self]
  · have hr : r e = 0 := Function.extend_apply' _ _ e he
    have hg : e ∉ range gi := fun ⟨i, hi⟩ => he ⟨.inl i, hi⟩
    have hz : e ∉ range zi := fun ⟨j, hj⟩ => he ⟨.inr j, hj⟩
    simp [hr, hg, hz]

/-- Move from the actual generator/witness indexing to the single indexing
used by the affine family. This transfer costs no real coordinate. -/
noncomputable def ChenRoleStreamWitness.canonicalize
    {n : ℕ} {a : ℤ} {ε : Fin 2} {L I G Z : Type*}
    [Fintype L] [DecidableEq L] [Fintype G] [Fintype Z]
    {M : Matroid (Fin n)} {F : ℤ → Set (Fin n)} {K : ParityWindow a ε → Set (Fin n)}
    {label : L → Fin n} {gi : G → L} {zi : Z → L} {test : L → Prop}
    {ι : I → L} {role : L → Fin 6} {R : Finset L}
    (W : ChenRoleStreamWitness M F K label gi zi test ι role R)
    (hmov : Function.Injective (Sum.elim gi zi))
    (hc : ∀ e, (e ∈ chenRoleGenerators role ↔ e ∈ range gi) ∧
      (e ∈ recordSixRoleAssignmentClass role 5 ↔ e ∈ range zi)) :
    ChenRoleStreamWitness M F K label (Subtype.val : chenRoleGenerators role → L)
      (Subtype.val : recordSixRoleAssignmentClass role 5 → L) test ι role R := by
  classical
  let g : G → chenRoleGenerators role := fun i => ⟨gi i, (hc (gi i)).1.mpr (mem_range_self _)⟩
  let z : Z → recordSixRoleAssignmentClass role 5 := fun i => ⟨zi i, (hc (zi i)).2.mpr (mem_range_self _)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => Sum.inl.inj (hmov (congrArg Subtype.val hij)), ?_⟩
    intro e
    obtain ⟨i, hi⟩ := (hc e.val).1.mp e.property
    exact ⟨i, Subtype.ext hi⟩
  have hz : Function.Bijective z := by
    refine ⟨fun i j hij => Sum.inr.inj (hmov (congrArg Subtype.val hij)), ?_⟩
    intro e
    obtain ⟨i, hi⟩ := (hc e.val).2.mp e.property
    exact ⟨i, Subtype.ext hi⟩
  let eg := Equiv.ofBijective g hg
  let ez := Equiv.ofBijective z hz
  have heG : gi ∘ eg.symm = Subtype.val := by
    funext e
    exact congrArg Subtype.val (eg.apply_symm_apply e)
  have heZ : zi ∘ ez.symm = Subtype.val := by
    funext e
    exact congrArg Subtype.val (ez.apply_symm_apply e)
  rw [← heG, ← heZ]
  exact W.reindex eg.symm ez.symm

/-- Package the naturally indexed streams, with all role classes recovered from
clock dates and retained occurrences, into the fixed-role certificate. -/
theorem chen_realized_role_certificate
    {n : ℕ} {a : ℤ} {ε : Fin 2} {L I G Z : Type*}
    [Fintype L] [DecidableEq L] [Fintype G] [Fintype Z]
    (M : Matroid (Fin n)) (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (label : L → Fin n) (gi : G → L) (zi : Z → L)
    (hmov : Function.Injective (Sum.elim gi zi)) (test : L → Prop) (ι : I → L) (R : Finset L)
    (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0) (hgap : ∀ i, ν i ≠ a + 1)
    (β : Z → ParityWindow a ε) :
    let g := label ∘ gi
    let z := label ∘ zi
    let old₁ := fun k : IntWindow a => F k.val
    let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
    let l₁ := blockLabel old₁ g
    let l₂ := blockLabel old₂ (Sum.elim g z)
    let t₁ := chenFirstTime (F := F) (a := a) g ν
    let t₂ := chenPhaseTime (F := F) (K := K) g z ν β
    let keep := fun i : G => @decide (Sum.inr (.inl i) ∈ keptOccurrences M l₂ t₂)
      (Classical.propDecidable _)
    let r := chenRealizedRole (a := a) (ε := ε) gi zi ν keep
    (∀ i, Sum.inr i ∈ keptOccurrences M l₁ t₁) →
    (∀ i, ν i = a → Sum.inr (.inl i) ∈ keptOccurrences M l₂ t₂) →
    (∀ j, Sum.inr (.inr j) ∈ keptOccurrences M l₂ t₂) →
    ∀ (p₁ : I → ChenFirstOld F a ⊕ G) (p₂ : I → ChenPhaseOld F a ε K ⊕ (G ⊕ Z)),
      (∀ i, IsPivot M l₁ t₁ (label (ι i)) (p₁ i)) →
      (∀ i, IsPivot M l₂ t₂ (label (ι i)) (p₂ i)) →
      (∀ i, ι i ∈ R ↔
        validBirthMark a ε (blockStage old₁ (windowPlacement a ν hν) (p₁ i)) = true ∧
        (ofLex (blockStage old₂ (phasePlacement (parityPlacement a ε ν hν) β) (p₂ i))).2 = true) →
      (∀ i ∈ R, test i) →
      Nonempty (ChenRoleStreamWitness M F K label (Subtype.val : chenRoleGenerators r → L)
        (Subtype.val : recordSixRoleAssignmentClass r 5 → L) test ι r R) := by
  classical
  intro g z old₁ old₂ l₁ l₂ t₁ t₂ keep r h₁ hA hZ p₁ p₂ hp₁ hp₂ hr ht
  have hrole := chenRealizedRole_gen (a := a) (ε := ε) gi zi ν keep hmov
  have hg (i : G) : Sum.inr (.inl i) ∈ keptOccurrences M l₂ t₂ ↔ r (gi i) ≠ 4 := by
    rw [show r (gi i) = _ from hrole i]
    by_cases hi : ν i = a
    · simp [hi, hA i hi]
    · by_cases hk : Sum.inr (.inl i) ∈ keptOccurrences M l₂ t₂ <;>
        by_cases hp : ν i % 2 = (ε.val : ℤ) <;> simp [hi, keep, hk, hp]
  let W : ChenRoleStreamWitness M F K label gi zi test ι r R :=
    ⟨ν, hν, hgap, β, keep, hrole, h₁, hg, hZ, p₁, p₂, hp₁, hp₂, hr, ht⟩
  exact ⟨W.canonicalize hmov (chenRealizedRole_classes gi zi ν keep hmov)⟩

end TightCorner


